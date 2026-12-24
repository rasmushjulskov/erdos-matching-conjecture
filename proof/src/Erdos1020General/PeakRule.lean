import Erdos1020General.PeakThreshold

/-! A checked proposal bounds the energy when any one label reaches the given threshold. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

open Pencil.Calc Outer.Test Low.Test
namespace Test

structure Valid (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (a : Bid ℝ) : Prop where
  fits : Fits g z b
  price : Price g z b a
  rebate : Rebate g z b a
  ends : Ends b a

open scoped Arithmetic in
def checkBid (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (a : Bid Wire) :=
  (checkFits g z b &&ₒ checkPrice g z b a &&ₒ checkRebate g z b a &&ₒ checkEnds b a).code

theorem valid {g : Gauge Wire} {z : Shelf Wire} {b : View Wire} {a : Bid Wire}
    (h : checkBid g z b a = true) : Valid g.read z.read b.read a.read := by
  change ((checkFits g z b).code && ((checkPrice g z b a).code &&
    ((checkRebate g z b a).code && (checkEnds b a).code))) = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨k,l,m,n⟩ := h
  exact ⟨Fits.sound _ _ _ ((checkFits g z b).sound k),
    Price.sound _ _ _ _ ((checkPrice g z b a).sound l),
    Rebate.sound _ _ _ _ ((checkRebate g z b a).sound m),
    Ends.sound _ _ ((checkEnds b a).sound n)⟩

variable {i j : ℕ} {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {a : Bid ℝ} {w : Fin n}

theorem Valid.below (c : Valid g z b a) (d : Block i m r g z b M T G H)
    (s : a.s ≤ shift m r G H w) : energy m r G H < a.L*(1-excess r G H) := by
  by_contra! h
  exact Trial.impossible ⟨d,c.price,c.rebate,s,h⟩ c.ends

theorem Valid.apply (c : Valid g z b a) (p : SetUp i m r g z)
    (q : Scene m r M T G H) (s : a.s ≤ shift m r G H w)
    (l : b.l ≤ excess r G H-eMin (m+1) r) (h : excess r G H-eMin (m+1) r ≤ b.h) :
    energy m r G H < a.L*(1-excess r G H) :=
  c.below (Block.make p q c.fits l h) s

end Test

#print axioms Test.valid
#print axioms Test.Valid.apply
end Erdos1020.Slice.Traces.Peak
