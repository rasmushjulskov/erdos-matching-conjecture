//! Untrusted projection of a bounded reference export. All output is read back
//! by catalog and checked against the reference by verify.py, then by NanoDa.
use anyhow::{anyhow, ensure, Context, Result};
use serde_json::{json, Value as J};
use std::collections::HashMap;
use std::io::{BufWriter, Write};
use std::path::PathBuf;

const NONE: u32 = u32::MAX;
const NAT: u32 = NONE - 1;
const STR: u32 = NONE - 2;
fn num(v: &J) -> u32 {
    u32::try_from(v.as_u64().unwrap()).unwrap()
}
fn lines(v: &J) -> &Vec<J> {
    v.as_array().unwrap()
}

struct Expr {
    row: u32,
    children: [u32; 3],
    constant: u32,
}
#[derive(Default)]
struct Decl {
    row: u32,
    ty: Vec<u32>,
    body: Vec<u32>,
    theorem: bool,
}
impl Decl {
    fn add(&mut self, rec: &J, names: &mut HashMap<u32, u32>, d: u32) -> Result<()> {
        ensure!(
            names.insert(num(&rec["name"]), d).is_none(),
            "repeated declaration"
        );
        self.ty.push(num(&rec["type"]));
        if let Some(val) = rec.get("value") {
            self.body.push(num(val));
        }
        if let Some(rs) = rec.get("rules") {
            for r in lines(rs) {
                self.body.push(num(&r["rhs"]));
            }
        }
        Ok(())
    }
}
struct Graph<'a> {
    rows: Vec<&'a str>,
    names: Vec<J>,
    levels: Vec<J>,
    params: HashMap<u32, u32>,
    expr: Vec<Expr>,
    decl: Vec<Decl>,
    symbols: HashMap<u32, u32>,
    thms: Vec<u32>,
    system: HashMap<String, u32>,
    always: Vec<u32>,
}
impl<'a> Graph<'a> {
    fn parse(raw: &'a str) -> Result<Self> {
        let mut g = Graph {
            rows: raw.lines().collect(),
            names: vec![J::Null],
            levels: vec![J::Null],
            params: HashMap::new(),
            expr: vec![],
            decl: vec![],
            symbols: HashMap::new(),
            thms: vec![],
            system: HashMap::new(),
            always: vec![],
        };
        let mut ids = vec![String::new()];
        for (i, s) in g.rows.iter().enumerate().skip(1) {
            let j: J = serde_json::from_str(s)?;
            let row = u32::try_from(i)?;
            if let Some(n) = j.get("in") {
                ensure!(num(n) as usize == g.names.len());
                let (pre, part) = if j.get("str").is_some() {
                    (
                        num(&j["str"]["pre"]),
                        j["str"]["str"].as_str().unwrap().to_owned(),
                    )
                } else {
                    (num(&j["num"]["pre"]), format!("{}", j["num"]["i"]))
                };
                let full = if pre == 0 {
                    part
                } else {
                    format!("{}.{part}", ids[pre as usize])
                };
                if matches!(full.as_str(), "Nat" | "Char.ofNat" | "String.ofList" | "Eq") {
                    ensure!(g.system.insert(full.clone(), num(n)).is_none());
                }
                ids.push(full);
                g.names.push(j);
            } else if let Some(l) = j.get("il") {
                ensure!(num(l) as usize == g.levels.len());
                if let Some(name) = j.get("param") {
                    g.params.insert(num(name), num(l));
                }
                g.levels.push(j);
            } else if let Some(e) = j.get("ie") {
                ensure!(num(e) as usize == g.expr.len());
                let kind = j.as_object().unwrap().keys().find(|k| *k != "ie").unwrap();
                let v = &j[kind];
                let mut node = Expr {
                    row,
                    children: [NONE; 3],
                    constant: NONE,
                };
                match kind.as_str() {
                    "app" => node.children = [num(&v["fn"]), num(&v["arg"]), NONE],
                    "lam" | "forallE" => node.children = [num(&v["type"]), num(&v["body"]), NONE],
                    "letE" => node.children = [num(&v["type"]), num(&v["body"]), num(&v["value"])],
                    "proj" => {
                        node.children[0] = num(&v["struct"]);
                        node.constant = num(&v["typeName"]);
                    }
                    "const" => node.constant = num(&v["name"]),
                    "natVal" => node.constant = NAT,
                    "strVal" => node.constant = STR,
                    "sort" | "bvar" => (),
                    _ => anyhow::bail!("unknown expression"),
                }
                g.expr.push(node);
            } else {
                let (k, v) = j.as_object().unwrap().iter().next().unwrap();
                let d = u32::try_from(g.decl.len())?;
                let mut info = Decl {
                    row,
                    theorem: k == "thm",
                    ..Default::default()
                };
                if k == "inductive" {
                    for group in ["types", "ctors", "recs"] {
                        for record in lines(&v[group]) {
                            info.add(record, &mut g.symbols, d)?;
                        }
                    }
                } else {
                    info.add(v, &mut g.symbols, d)?;
                }
                if info.theorem {
                    g.thms.push(d);
                }
                if k == "quot" {
                    g.always.push(d);
                }
                g.decl.push(info);
            }
        }
        if !g.always.is_empty() {
            g.always.push(g.symbols[&g.system["Eq"]]);
        }
        Ok(g)
    }

    fn select(&self, full: &[bool], todo: &[u32]) -> Result<(Vec<bool>, Vec<bool>)> {
        let mut keep_expr = vec![false; self.expr.len()];
        let mut keep_decl = vec![false; self.decl.len()];
        let mut decls = todo.to_vec();
        decls.extend(&self.always);
        let mut exprs = vec![];
        while let Some(d) = decls.pop() {
            if std::mem::replace(&mut keep_decl[d as usize], true) {
                continue;
            }
            let info = &self.decl[d as usize];
            exprs.extend_from_slice(&info.ty);
            if !info.theorem || full[d as usize] {
                exprs.extend_from_slice(&info.body);
            }
            while let Some(e) = exprs.pop() {
                if std::mem::replace(&mut keep_expr[e as usize], true) {
                    continue;
                }
                let x = &self.expr[e as usize];
                exprs.extend(x.children.into_iter().filter(|n| *n != NONE));
                let mut need = |n| -> Result<()> {
                    decls.push(
                        *self
                            .symbols
                            .get(&n)
                            .ok_or_else(|| anyhow!("unknown declaration {n}"))?,
                    );
                    Ok(())
                };
                match x.constant {
                    NONE => (),
                    NAT => need(self.system["Nat"])?,
                    STR => {
                        need(self.system["Char.ofNat"])?;
                        need(self.system["String.ofList"])?;
                    }
                    n => need(n)?,
                }
            }
        }
        Ok((keep_expr, keep_decl))
    }

    fn write(&self, list: &[usize], copies: &[usize], path: PathBuf) -> Result<()> {
        let own: Vec<u32> = list.iter().map(|&x| self.thms[x]).collect();
        let mut full = vec![false; self.decl.len()];
        for &t in copies {
            full[self.thms[t] as usize] = true;
        }
        for &d in &own {
            full[d as usize] = true;
        }
        let (exprs, decls) = self.select(&full, &own)?;
        let mut out = Emitter {
            file: BufWriter::new(std::fs::File::create(path)?),
            g: self,
            names: vec![NONE; self.names.len()],
            levels: vec![NONE; self.levels.len()],
            exprs: vec![NONE; self.expr.len()],
            n: 1,
            l: 1,
            e: 0,
        };
        out.names[0] = 0;
        out.levels[0] = 0;
        writeln!(out.file, "{}", self.rows[0])?;
        let mut next = 0;
        let mut assumed = 0;
        for (di, d) in self.decl.iter().enumerate() {
            if !decls[di] {
                continue;
            }
            while next < self.expr.len() && self.expr[next].row < d.row {
                if exprs[next] {
                    let j = serde_json::from_str(self.rows[self.expr[next].row as usize])?;
                    out.expr(next, j)?;
                }
                next += 1;
            }
            let mut j: J = serde_json::from_str(self.rows[d.row as usize])?;
            if d.theorem && !full[di] {
                let t = &j["thm"];
                j = json!({"axiom":{"type":t["type"],"levelParams":t["levelParams"],"name":t["name"],"isUnsafe":false}});
                assumed += 1;
            }
            if let Some(v) = j.get_mut("inductive") {
                for group in ["types", "ctors", "recs"] {
                    for v in v[group].as_array_mut().unwrap() {
                        out.record(v)?;
                    }
                }
            } else {
                out.record(j.as_object_mut().unwrap().values_mut().next().unwrap())?;
            }
            out.emit(&j)?;
        }
        out.file.flush()?;
        eprintln!(
            "{} owners, {assumed} imports, {} expressions",
            list.len(),
            out.e
        );
        Ok(())
    }
}

struct Emitter<'a> {
    file: BufWriter<std::fs::File>,
    g: &'a Graph<'a>,
    names: Vec<u32>,
    levels: Vec<u32>,
    exprs: Vec<u32>,
    n: u32,
    l: u32,
    e: u32,
}
impl Emitter<'_> {
    fn emit(&mut self, j: &J) -> Result<()> {
        serde_json::to_writer(&mut self.file, j)?;
        self.file.write_all(b"\n")?;
        Ok(())
    }
    fn name(&mut self, x: &mut J) -> Result<()> {
        let i = num(x) as usize;
        if self.names[i] == NONE {
            let mut row = self.g.names[i].clone();
            let field = if row.get("str").is_some() {
                "str"
            } else {
                "num"
            };
            self.name(&mut row[field]["pre"])?;
            row["in"] = self.n.into();
            self.names[i] = self.n;
            self.n += 1;
            self.emit(&row)?;
        }
        *x = self.names[i].into();
        Ok(())
    }
    fn level(&mut self, x: &mut J) -> Result<()> {
        let i = num(x) as usize;
        if self.levels[i] == NONE {
            let mut row = self.g.levels[i].clone();
            for (k, v) in row.as_object_mut().unwrap() {
                match k.as_str() {
                    "param" => self.name(v)?,
                    "succ" => self.level(v)?,
                    "max" | "imax" => {
                        for child in v.as_array_mut().unwrap() {
                            self.level(child)?;
                        }
                    }
                    _ => (),
                }
            }
            row["il"] = self.l.into();
            self.levels[i] = self.l;
            self.l += 1;
            self.emit(&row)?;
        }
        *x = self.levels[i].into();
        Ok(())
    }
    fn remap(&self, v: &mut J) -> Result<()> {
        let i = num(v) as usize;
        ensure!(self.exprs[i] != NONE, "missing earlier expression");
        *v = self.exprs[i].into();
        Ok(())
    }
    fn expr(&mut self, i: usize, mut row: J) -> Result<()> {
        for (k, v) in row.as_object_mut().unwrap() {
            match k.as_str() {
                "const" => {
                    self.name(&mut v["name"])?;
                    for l in v["us"].as_array_mut().unwrap() {
                        self.level(l)?;
                    }
                }
                "app" => {
                    self.remap(&mut v["fn"])?;
                    self.remap(&mut v["arg"])?;
                }
                "lam" | "forallE" | "letE" => {
                    self.name(&mut v["name"])?;
                    for field in ["type", "body", "value"] {
                        if let Some(e) = v.get_mut(field) {
                            self.remap(e)?;
                        }
                    }
                }
                "proj" => {
                    self.name(&mut v["typeName"])?;
                    self.remap(&mut v["struct"])?;
                }
                "sort" => self.level(v)?,
                _ => (),
            }
        }
        row["ie"] = self.e.into();
        self.exprs[i] = self.e;
        self.e += 1;
        self.emit(&row)
    }
    fn record(&mut self, v: &mut J) -> Result<()> {
        self.name(&mut v["name"])?;
        for p in v["levelParams"].as_array_mut().unwrap() {
            let mut level = self.g.params[&num(p)].into();
            self.level(&mut level)?;
            self.name(p)?;
        }
        for f in ["all", "ctors"] {
            if let Some(xs) = v.get_mut(f) {
                for n in xs.as_array_mut().unwrap() {
                    self.name(n)?;
                }
            }
        }
        if let Some(n) = v.get_mut("induct") {
            self.name(n)?;
        }
        for f in ["type", "value"] {
            if let Some(e) = v.get_mut(f) {
                self.remap(e)?;
            }
        }
        if let Some(rs) = v.get_mut("rules") {
            for r in rs.as_array_mut().unwrap() {
                self.name(&mut r["ctor"])?;
                self.remap(&mut r["rhs"])?;
            }
        }
        Ok(())
    }
}
fn main() -> Result<()> {
    let args: Vec<_> = std::env::args_os().skip(1).map(PathBuf::from).collect();
    ensure!(
        matches!(args.len(), 3 | 4),
        "project REFERENCE.ndjson PLAN.json OUTDIR [ALWAYS_FULL.json]"
    );
    let raw = std::fs::read_to_string(&args[0])?;
    let graph = Graph::parse(&raw)?;
    let plan: Vec<Vec<usize>> = serde_json::from_slice(&std::fs::read(&args[1])?)?;
    let copies: Vec<usize> = if args.len() == 4 {
        serde_json::from_slice(&std::fs::read(&args[3])?)?
    } else {
        Vec::new()
    };
    std::fs::create_dir_all(&args[2])?;
    for (i, list) in plan.iter().enumerate() {
        graph
            .write(list, &copies, args[2].join(format!("part-{i:04}.ndjson")))
            .with_context(|| format!("writing piece {i}"))?;
    }
    Ok(())
}
