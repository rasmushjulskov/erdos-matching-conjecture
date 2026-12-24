/-- Printing by large decimal blocks preserves the stock export's natural
    literals without traversing the entire number once per decimal digit. -/
private partial def decimalBlocks (i : Nat) : String :=
  if i < 1000000000000000000 then toString i
  else
    let width := 18 * max 1 (i.log2 / 120)
    let factor := 10 ^ width
    let high := i / factor
    let low := decimalBlocks (i - high * factor)
    decimalBlocks high ++ String.ofList (List.replicate (width - low.length) '0') ++ low
