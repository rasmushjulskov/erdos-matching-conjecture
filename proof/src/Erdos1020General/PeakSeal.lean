import Erdos1020General.PeakLastCheck
import Erdos1020General.NodeInterval
import Erdos1020General.PeakRule
import Erdos1020General.PeakBefore

/-! Joining the two-node intervals and the last-label test on one band
of ranks. The label level and the excess are split separately; both
sides of every cut contain the common endpoint. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Seal
open Pencil.Calc Outer.Test Low.Test Peak.Test Nodes
open LinkPrice.Near (Pack Closed)
variable {n m r i j : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
variable {g : Gauge Wire} {z : Shelf Wire} {b : View Wire} {a : Bid Wire} {l u v s t : Wire}

def under (c : Option Wire) (m r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop :=
  match c with
  | none => True
  | some s => ∀ w, shift m r G H w ≤ s.value

/-- No scene in the band with a label at least s, all labels under the cap c,
and the excess between l and u above its minimum. -/
def Empty (i j : ℕ) (s : Wire) (c : Option Wire) (l u : Wire) : Prop :=
  ∀ ⦃n m r : ℕ⦄ ⦃M T : Row n⦄ ⦃G : Family n⦄ ⦃H : Row n → ℝ⦄, Cuts i j r → Scene m r M T G H →
    (∃ w, s.value ≤ shift m r G H w) → under c m r G H →
    l.value ≤ excess r G H-eMin (m+1) r → excess r G H-eMin (m+1) r ≤ u.value → False

def Band (i j : ℕ) : Prop :=
  ∀ ⦃n m r : ℕ⦄ ⦃M T : Row n⦄ ⦃G : Family n⦄ ⦃H : Row n → ℝ⦄, Cuts i j r → Scene m r M T G H → False

theorem Empty.join {c : Option Wire} (h : Empty i j s c l u) (g : Empty i j s c u v) :
    Empty i j s c l v := by
  intro n m r M T G H d q w o a b
  rcases le_total (excess r G H-eMin (m+1) r) u.value with k|k
  · exact h d q w o a k
  exact g d q w o k b

open scoped Arithmetic in
theorem low {c : Option Wire} {D : List Item} (hi : 3 ≤ i)
    (x : (shelfTest i j g z).code = true) (p : checkBid g z b a = true)
    (e : testRows g z b (c.getD b.S) a.L z.v₀ (a.L*(1-b.el)) D = true) :
    Empty i j a.s c b.l b.h := by
  intro n m r M T G H t q ⟨w,s⟩ o k h
  have y := set_up hi q.hm t x
  have f := valid p
  have d := Block.make y q f.fits k h
  have room := (f.below d s).le
  have cap : ∀ w, shift m r G H w ≤ (c.getD b.S).value := by
    cases c with
    | none => exact d.top
    | some s => exact o
  refine testRows.sound ⟨d,cap,room⟩ (room.trans ?_) D z.v₀ e (d.p.floor d.q)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left d.l 1)
    (nonneg_of_mul_nonneg_left (d.v.le.trans room) d.u0)

theorem high {c : Option Wire} {x : Pack} (hi : 3 ≤ i)
    (y : (shelfTest i j g z).code = true) (p : checkBid g z b a = true) (h : Closed i j x)
    (e : x.v.L = a.L) (k : x.w = b.l) : Empty i j a.s c b.l b.h := by
  intro n m r M T G H t q ⟨w,s⟩ _ l u
  have f := valid p
  have room := (f.apply (set_up hi q.hm t y) q s l u).le
  rw [← k] at l
  apply h t q l
  rw [e]
  exact room

open scoped Arithmetic in
theorem opened {t : Test.Top Wire} {D : List Item} (hi : 3 ≤ i)
    (x : (shelfTest i j g z).code = true) (p : checkTop g z b t = true)
    (e : testRows g z b s (t.M/(1-b.eh)) z.v₀ t.M D = true)
    (k : b.l = l) (h : b.h = u) (o : Empty i j s none l u) (lo : l.value ≤ 0) (up : 1/10 ≤ u.value) :
    Band i j := by
  intro n m r M T G H c q
  have small := q.small
  have le := lo.trans (sub_nonneg.mpr q.e)
  have ge := le_trans (show excess r G H-eMin (m+1) r ≤ 1/10 by linarith only [small]) up
  apply o c q _ trivial le ge
  by_contra w
  push Not at w
  obtain ⟨f,y⟩ := top_ok p
  subst k h
  have d := Block.make (set_up hi q.hm c x) q f le ge
  have bound := d.early y
  have a : 0 < 1-b.read.eh := sub_pos.mpr f.e1
  have M : 0 ≤ t.read.M := one_pos.le.trans y.one
  have room : energy m r G H ≤ (t.M/(1-b.eh)).value*(1-excess r G H) := by
    refine bound.trans ?_
    change t.read.M ≤ t.read.M/(1-b.read.eh)*(1-excess r G H)
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left d.h 1) M
  exact testRows.sound ⟨d,fun a => (w a).le,room⟩ bound D z.v₀ e (d.p.floor d.q)

/-- A cut in the label level: labels below t are treated with the cap t. -/
theorem raise (h : Empty i j s (some t) l u) (g : Empty i j t none l u) :
    Empty i j s none l u := by
  intro n m r M T G H d q w _ a b
  by_cases c : ∃ w, t.value ≤ shift m r G H w
  · exact g d q c trivial a b
  push Not at c
  exact h d q w (fun w => (c w).le) a b

open scoped Arithmetic in
theorem zero : (0 : Wire).value ≤ 0 := le_refl (0:ℝ)
open scoped Arithmetic in
theorem tenth : 1/10 ≤ (1/10 : Wire).value := le_refl (1/10:ℝ)

#print axioms Empty.join
#print axioms low
#print axioms high
#print axioms opened
#print axioms raise
end Erdos1020.Slice.Traces.Peak.Seal
