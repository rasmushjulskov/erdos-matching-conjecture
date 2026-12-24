//! Check dependencies on demand whenever a declaration is reached.
//! A definition cannot silently refer to a missing declaration, a forward
//! declaration or itself. A mutual inductive block is one atomic declaration.
use super::{idx, Hash, J};
use anyhow::{ensure, Context, Result};
use std::collections::HashSet;

const END: u32 = u32::MAX;
const NAT: u32 = END - 1;
const STR: u32 = END - 2;

struct Uses {
    symbol: u32,
    children: [u32; 3],
    seen: bool,
}

#[derive(Default)]
pub struct Order {
    expr: Vec<Uses>,
    known: HashSet<Hash>,
    nat: bool,
    char_of_nat: bool,
    string_of_list: bool,
}

fn index(x: &J) -> Result<u32> {
    let n = idx(x)? as u32;
    ensure!(n < STR, "reserved index");
    Ok(n)
}

impl Order {
    fn check(&mut self, rec: &J, names: &[Hash]) -> Result<()> {
        let mut todo = vec![index(&rec["type"])?];
        if let Some(val) = rec.get("value") {
            todo.push(index(val)?);
        }
        if let Some(rules) = rec.get("rules") {
            for rule in rules.as_array().context("missing rules")? {
                todo.push(index(&rule["rhs"])?);
            }
        }
        while let Some(i) = todo.pop() {
            let node = self
                .expr
                .get_mut(i as usize)
                .context("unknown expression")?;
            if std::mem::replace(&mut node.seen, true) {
                continue;
            }
            match node.symbol {
                END => (),
                NAT => ensure!(self.nat, "unbound Nat literal"),
                STR => ensure!(
                    self.char_of_nat && self.string_of_list,
                    "unbound string literal"
                ),
                k => ensure!(
                    self.known
                        .contains(names.get(k as usize).context("unknown name")?),
                    "missing or forward constant {k} in declaration {}",
                    rec["name"]
                ),
            }
            todo.extend(node.children.into_iter().filter(|n| *n != END));
        }
        Ok(())
    }

    fn register(&mut self, rec: &J, names: &[Hash], path: &[(usize, J)]) -> Result<()> {
        let n = idx(&rec["name"])?;
        ensure!(
            self.known.insert(*names.get(n).context("unknown name")?),
            "duplicate declaration"
        );
        let (pre, field) = &path[n];
        if *pre == 0 && field == "Nat" {
            self.nat = true;
        }
        if path[*pre].0 == 0 {
            self.char_of_nat |= path[*pre].1 == "Char" && field == "ofNat";
            self.string_of_list |= path[*pre].1 == "String" && field == "ofList";
        }
        Ok(())
    }

    pub fn row(&mut self, row: &J, names: &[Hash], path: &[(usize, J)]) -> Result<()> {
        if row.get("in").is_some() || row.get("il").is_some() {
            return Ok(());
        }
        if let Some(key) = row.get("ie") {
            ensure!(idx(key)? == self.expr.len(), "expression numbering");
            let mut x = Uses {
                symbol: END,
                children: [END; 3],
                seen: false,
            };
            let (tag, v) = row
                .as_object()
                .context("not an object")?
                .iter()
                .find(|(k, _)| *k != "ie")
                .context("missing tag")?;
            match tag.as_str() {
                "const" => x.symbol = index(&v["name"])?,
                "proj" => {
                    x.symbol = index(&v["typeName"])?;
                    x.children[0] = index(&v["struct"])?;
                }
                "natVal" => x.symbol = NAT,
                "strVal" => x.symbol = STR,
                "app" => x.children = [index(&v["fn"])?, index(&v["arg"])?, END],
                "lam" | "forallE" => x.children = [index(&v["type"])?, index(&v["body"])?, END],
                "letE" => {
                    x.children = [index(&v["type"])?, index(&v["body"])?, index(&v["value"])?]
                }
                "bvar" | "sort" => (),
                _ => anyhow::bail!("unsupported reference"),
            }
            self.expr.push(x);
        } else if let Some(v) = row.get("inductive") {
            let mut records = Vec::new();
            for label in ["types", "ctors", "recs"] {
                for member in v[label].as_array().context("missing inductive entries")? {
                    self.register(member, names, path)?;
                    records.push(member);
                }
            }
            for record in records {
                self.check(record, names)?;
            }
        } else {
            let v = row
                .as_object()
                .context("not an object")?
                .values()
                .next()
                .context("empty declaration")?;
            self.check(v, names)?;
            self.register(v, names, path)?;
        }
        Ok(())
    }
}
