import Erdos1020General.LinkPriceAll

/-! No family on the score line has middle excess above the rank-dependent
cutoffs. The only inductive hypothesis here is LS at m at the same rank. -/

open EMC EMC.Spec
namespace Erdos1020.Slice.LinkPrice
open Traces Traces.Moments

theorem proved : Goal := Saved.sufficient Saved.all_prices

theorem beyond {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
    (cut : Range m r) (q : Frame m r M T) (o : OnLine (m+1) r G H)
    (ls : LSStatement m r) (l : eMin (m+1) r + 1/10 ≤ excess r G H)
    (h : excess r G H ≤ eMin (m+1) r + 3/10) : False :=
  proved cut q o ls l h

theorem middle {n m r : ℕ} (cut : Range m r)
    {u : Setup n m r} (a : Admissible u .middle) : False :=
  excluded proved cut a

#print axioms proved
#print axioms beyond
#print axioms middle
end Erdos1020.Slice.LinkPrice
