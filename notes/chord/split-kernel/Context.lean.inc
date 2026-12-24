  /-- Extra declarations in legacy glue modules. None are installed in Lean. -/
  extra : NameMap ConstantInfo := {}
  /-- The only declarations eligible for a type-only export are theorems. -/
  earlier : NameHashSet := {}

private def Context.forExport (ctx : Context) (n : Name) : Option ConstantInfo := do
  let c ← ctx.extra.get? n <|> ctx.env.find? n
  if let .thmInfo t := c then
    if ctx.earlier.contains n then
      return .axiomInfo { toConstantVal := t.toConstantVal, isUnsafe := false }
  return c
