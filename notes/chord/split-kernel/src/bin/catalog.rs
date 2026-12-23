//! Independent reader for Lean 4's 3.1 NDJSON. No partition information is input.
//! Every local reference is replaced by a domain-separated Merkle digest of the
//! object it denotes. Declaration names also retain their typed components.
use anyhow::{bail, ensure, Context, Result};
use serde_json::{json, Value as J};
use sha2::{Digest, Sha256};
use std::io::{BufRead, Write};

#[path = "../order.rs"]
mod order;

type Hash = [u8; 32];

fn hash(domain: &str, data: &J) -> Hash {
    let mut h = Sha256::new();
    h.update(domain.as_bytes());
    h.update([0]);
    h.update(serde_json::to_vec(data).unwrap());
    h.finalize().into()
}
fn idx(j: &J) -> Result<usize> {
    Ok(u32::try_from(j.as_u64().context("expected natural number")?)? as usize)
}
fn fields(j: &J, fs: &str) -> Result<()> {
    let m = j.as_object().context("expected object")?;
    ensure!(
        fs.split_whitespace().count() == m.len()
            && fs.split_whitespace().all(|f| m.contains_key(f)),
        "expected fields {fs}"
    );
    Ok(())
}
fn get(xs: &[Hash], x: &J) -> Result<J> {
    Ok(J::String(hex::encode(
        xs.get(idx(x)?).context("out-of-range or forward index")?,
    )))
}
fn many(xs: &[Hash], v: &mut J) -> Result<()> {
    for x in v.as_array_mut().context("expected array")? {
        *x = get(xs, x)?;
    }
    Ok(())
}

struct Catalog {
    names: Vec<Hash>,
    path: Vec<(usize, J)>,
    levels: Vec<Hash>,
    exprs: Vec<Hash>,
}

impl Catalog {
    fn new() -> Self {
        Self {
            names: vec![hash("name", &json!("anonymous"))],
            path: vec![(0, J::Null)],
            levels: vec![hash("level", &json!("zero"))],
            exprs: vec![],
        }
    }

    fn component_path(&self, mut i: usize) -> Result<J> {
        let mut v = Vec::new();
        while i != 0 {
            let (parent, part) = self.path.get(i).context("name outside table")?;
            v.push(part.clone());
            i = *parent;
        }
        v.reverse();
        ensure!(!v.is_empty(), "anonymous declaration");
        Ok(J::Array(v))
    }

    fn intern(&mut self, mut row: J, out: &mut impl Write) -> Result<()> {
        let obj = row.as_object_mut().context("non-object line")?;
        let table = ["in", "il", "ie"]
            .into_iter()
            .find(|k| obj.contains_key(*k));
        let key = table.map(|k| obj.remove(k).unwrap());
        ensure!(obj.len() == 1, "mixed row");
        let (tag, v) = obj.iter_mut().next().unwrap();
        let k = tag.as_str();
        match table {
            Some("in") => {
                ensure!(idx(&key.unwrap())? == self.names.len(), "name numbering");
                let part = match k {
                    "num" => {
                        fields(v, "pre i")?;
                        idx(&v["i"])?;
                        v["i"].clone()
                    }
                    "str" => {
                        fields(v, "pre str")?;
                        ensure!(v["str"].is_string());
                        v["str"].clone()
                    }
                    _ => bail!("unknown name tag {k}"),
                };
                let pre = idx(&v["pre"])?;
                v["pre"] = get(&self.names, &v["pre"])?;
                self.path.push((pre, part));
                self.names.push(hash("name", &row));
            }
            Some("il") => {
                ensure!(idx(&key.unwrap())? == self.levels.len(), "level numbering");
                match k {
                    "succ" => *v = get(&self.levels, v)?,
                    "max" | "imax" => {
                        many(&self.levels, v)?;
                        ensure!(v.as_array().unwrap().len() == 2);
                    }
                    "param" => *v = get(&self.names, v)?,
                    _ => bail!("unknown level tag {k}"),
                }
                self.levels.push(hash("level", &row));
            }
            Some("ie") => {
                ensure!(
                    idx(&key.unwrap())? == self.exprs.len(),
                    "expression numbering"
                );
                match k {
                    "bvar" => {
                        idx(v)?;
                    }
                    "natVal" | "strVal" => ensure!(v.is_string()),
                    "sort" => *v = get(&self.levels, v)?,
                    "const" => {
                        fields(v, "name us")?;
                        v["name"] = get(&self.names, &v["name"])?;
                        many(&self.levels, &mut v["us"])?;
                    }
                    "app" => {
                        fields(v, "fn arg")?;
                        for f in ["fn", "arg"] {
                            v[f] = get(&self.exprs, &v[f])?;
                        }
                    }
                    "proj" => {
                        fields(v, "typeName idx struct")?;
                        v["typeName"] = get(&self.names, &v["typeName"])?;
                        v["struct"] = get(&self.exprs, &v["struct"])?;
                    }
                    "lam" | "forallE" | "letE" => {
                        if k == "letE" {
                            fields(v, "name type value body nondep")?;
                            v["value"] = get(&self.exprs, &v["value"])?;
                            ensure!(v["nondep"] == false, "unexpected let flag");
                        } else {
                            fields(v, "name type body binderInfo")?;
                            ensure!(matches!(
                                v["binderInfo"].as_str(),
                                Some("default" | "implicit" | "strictImplicit" | "instImplicit")
                            ));
                            v.as_object_mut().unwrap().remove("binderInfo");
                        }
                        // LeanExport interns Expr with Lean.Expr.eqv: local binder
                        // names and annotations come from the first alpha-equivalent
                        // term visited. Binding itself is by de Bruijn index.
                        get(&self.names, &v["name"])?;
                        v.as_object_mut().unwrap().remove("name");
                        for f in ["type", "body"] {
                            v[f] = get(&self.exprs, &v[f])?;
                        }
                    }
                    _ => bail!("unsupported expression {k}"),
                }
                self.exprs.push(hash("expr", &row));
            }
            None => {
                let mut entries = Vec::new();
                if k == "inductive" {
                    fields(v, "types ctors recs")?;
                    ensure!(v["types"].as_array().is_some_and(|a| !a.is_empty()));
                    for group in ["types", "ctors", "recs"] {
                        for member in v[group].as_array_mut().context("bad inductive block")? {
                            entries.push(self.record(group, member)?);
                        }
                    }
                } else {
                    entries.push(self.record(k, v)?);
                }
                // The digest of a member binds its entire mutual block including rules.
                let full = hex::encode(hash("declaration", &row));
                let kind = row.as_object().unwrap().keys().next().unwrap();
                for (path, sig) in entries {
                    serde_json::to_writer(&mut *out, &json!([path, kind, sig, full]))?;
                    out.write_all(b"\n")?;
                }
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    fn record(&self, k: &str, v: &mut J) -> Result<(J, String)> {
        fields(v, match k {
            "def" => "name levelParams type value hints safety all",
            "opaque" => "name levelParams type value all isUnsafe",
            "thm" => "name levelParams type value all",
            "axiom" => "name levelParams type isUnsafe",
            "quot" => "name levelParams type kind",
            "types" => "name levelParams type numParams numIndices all ctors numNested isRec isReflexive isUnsafe",
            "ctors" => "name levelParams type induct cidx numParams numFields isUnsafe",
            "recs" => "name levelParams type all numParams numIndices numMotives numMinors rules k isUnsafe",
            _ => bail!("unsupported declaration {k}"),
        })?;
        if let Some(b) = v.get("isUnsafe") {
            ensure!(b == false, "unsafe declaration");
        }
        if k == "def" {
            ensure!(v["safety"] == "safe", "non-safe definition");
        }
        let path = self.component_path(idx(&v["name"])?)?;
        v["name"] = get(&self.names, &v["name"])?;
        many(&self.names, &mut v["levelParams"])?;
        v["type"] = get(&self.exprs, &v["type"])?;
        let sig = hash(
            "interface",
            &json!([v["name"], v["levelParams"], v["type"]]),
        );
        for f in ["all", "ctors"] {
            if let Some(xs) = v.get_mut(f) {
                many(&self.names, xs)?;
            }
        }
        if k == "ctors" {
            v["induct"] = get(&self.names, &v["induct"])?;
        }
        if let Some(x) = v.get_mut("value") {
            *x = get(&self.exprs, x)?;
        }
        if k == "recs" {
            for rule in v["rules"].as_array_mut().context("expected rules")? {
                fields(rule, "ctor nfields rhs")?;
                rule["ctor"] = get(&self.names, &rule["ctor"])?;
                rule["rhs"] = get(&self.exprs, &rule["rhs"])?;
            }
        }
        Ok((path, hex::encode(sig)))
    }
}

fn main() -> Result<()> {
    let path = std::env::args_os().nth(1).context("catalog INPUT.ndjson")?;
    let file = std::io::BufReader::new(std::fs::File::open(path)?);
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let mut cat = Catalog::new();
    let mut order = std::env::args().nth(2).map(|arg| {
        assert_eq!(arg, "--piece");
        order::Order::default()
    });
    let mut lines = file.lines();
    let header = lines.next().context("missing header")??;
    ensure!(
        header
            == r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"5045d0056413266e57c625dcd7c365b10e377c52","version":"4.34.1"}}}"#,
        "unrecognized export"
    );
    for (i, line) in lines.enumerate() {
        let line = line?;
        let row: J = serde_json::from_str(&line)?;
        // Reject multiple encodings, including ambiguous duplicate object keys.
        ensure!(
            serde_json::to_string(&row)? == line,
            "noncanonical JSON at line {}",
            i + 2
        );
        if let Some(check) = &mut order {
            check
                .row(&row, &cat.names, &cat.path)
                .with_context(|| format!("order at line {}", i + 2))?;
        }
        cat.intern(row, &mut out)
            .with_context(|| format!("export line {}", i + 2))?;
    }
    out.flush()?;
    eprintln!(
        "{} names, {} levels, {} expressions",
        cat.names.len(),
        cat.levels.len(),
        cat.exprs.len()
    );
    Ok(())
}
