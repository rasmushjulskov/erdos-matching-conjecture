import Erdos1020General.RankMargin

/-! The certificate for a single interval consists only of a price polygon and scalar values. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc Outer.Test
namespace Test

open Ordered.Sections
variable {i j : ℕ} {g : Gauge ℝ}

structure Cell where
  panel : Panel Wire
  z : Design Wire
  chain : List (Knot Wire)
  bill : Ledger Wire

def validCell (d : Gauge Wire) (w : Cell) :=
  let b := w.panel
  let z := w.z
  let a := w.bill
  (checkLimits d b).code && prices z.rt z.s w.chain &&
  (checkNonnegative z).code && (checkFinalPrices d b z).code &&
  (checkSteps d b z).code && (checkBudget d b z).code &&
  (checkCharges d b z a).code && (checkBill d b z a).code

theorem valid_ok {d : Gauge Wire} {w : Cell} (h : validCell d w = true) :
    Good d.read w.panel.read w.z.read w.bill.read := by
  simp only [validCell,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨l,r⟩,a⟩,b⟩,c⟩,e⟩,f⟩,u⟩ := h
  exact ⟨Limits.sound _ _ ((checkLimits _ _).sound l),rates r,
    Nonnegative.sound _ ((checkNonnegative _).sound a),
    FinalPrices.sound _ _ _ ((checkFinalPrices _ _ _).sound b),
    Steps.sound _ _ _ ((checkSteps _ _ _).sound c),
    Budget.sound _ _ _ ((checkBudget _ _ _).sound e),
    Charges.sound _ _ _ _ ((checkCharges _ _ _ _).sound f),
    Bill.sound _ _ _ _ ((checkBill _ _ _ _).sound u)⟩

def rowRun (d : Gauge Wire) (v u l w : Wire) : List Cell → Bool
  | [] => (w ≤ₒ l).code
  | a::xs => (a.panel.L ≤ₒ l).code && (a.panel.V ≤ₒ v).code && (u ≤ₒ a.panel.M).code &&
    validCell d a && rowRun d v u a.panel.W w xs

def Strip (g : Gauge ℝ) (v u l w : ℝ) : Prop :=
  ∀ {i n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ},
    Scene m r M T G H → InBand i m r g → v ≤ energy m r G H → energy m r G H ≤ u →
      l ≤ excess r G H - eMin (m+1) r → excess r G H - eMin (m+1) r ≤ w →
        ∃ z, Defeat z m r G H

theorem strip {d : Gauge Wire} {v u l w : Wire} {xs : List Cell}
    (pass : rowRun d v u l w xs = true) (width : l.value < w.value) :
    Strip d.read v.value u.value l.value w.value := by
  induction xs generalizing l with
  | nil =>
    intro i n m r M T G H q p a b c e
    exact (width.not_ge ((weak w l).sound pass)).elim
  | cons x xs ih =>
    simp only [rowRun,Bool.and_eq_true] at pass
    obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,j⟩,k⟩ := pass
    intro i n m r M T G H q p a b c e
    rcases le_or_gt (excess r G H-eMin (m+1) r) x.panel.W.value with y|y
    · exact ⟨_,(valid_ok j).win q p ⟨((weak _ _).sound h1).trans c,y,
        ((weak _ _).sound h2).trans a,b.trans ((weak _ _).sound h3)⟩⟩
    · exact ih k (y.trans_le e) q p a b y.le e

end Test

#print axioms Test.valid_ok
#print axioms Test.strip
end Erdos1020.Slice.Traces.Low
