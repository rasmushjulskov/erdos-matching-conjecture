import Erdos1020General.LinkPriceForm
import Erdos1020General.LinkPriceKnots
import Erdos1020General.OuterWire

/-! A polynomial argument paired with its exact real value at every t.
The input segment is homogeneous of degree one, even at the endpoints. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice.Homogeneous
open Traces.Pencil.Calc Traces.Outer.Test

structure Expr where
  code : Form
  val : ℝ → ℝ
  yes : ∀ t, code.Exact t (val t)

def const (u : Wire) : Expr :=
  ⟨⟨[(u.code.l:ℤ)-u.code.r],u.code.d⟩,fun _ => u.value,fun _ h => by
    simpa [value] using u.yes h⟩

instance : One Expr := ⟨const (number 1)⟩
instance : Zero Expr := ⟨const (number 0)⟩
instance : Add Expr := ⟨fun a b =>
  ⟨a.code.add b.code,fun t => a.val t+b.val t,fun t => (a.yes t).add (b.yes t)⟩⟩
instance : Sub Expr := ⟨fun a b =>
  ⟨a.code.sub b.code,fun t => a.val t-b.val t,fun t => (a.yes t).sub (b.yes t)⟩⟩
instance : Mul Expr := ⟨fun a b =>
  ⟨a.code.mul b.code,fun t => a.val t*b.val t,fun t => (a.yes t).mul (b.yes t)⟩⟩

def unit : Expr := ⟨⟨[1,1],1⟩,fun _ => 1,fun t _ => by simp [value]⟩
def point : Expr := ⟨⟨[0,1],1⟩,fun t => t,fun t _ => by simp [value]⟩
def mix (lo hi : Wire) (P : Expr) := const lo*(unit-P)+const hi*P

variable {a b : Expr} {t : ℝ}

theorem val_const (u : Wire) (t : ℝ) : (const u).val t = u.value := rfl
theorem val_one (t : ℝ) : (1:Expr).val t = 1 := by change ((1:ℕ):ℝ) = _; simp
theorem val_zero (t : ℝ) : (0:Expr).val t = 0 := by change ((0:ℕ):ℝ) = _; simp
theorem val_add (a b : Expr) (t : ℝ) : (a+b).val t = a.val t+b.val t := rfl
theorem val_sub (a b : Expr) (t : ℝ) : (a-b).val t = a.val t-b.val t := rfl
theorem val_mul (a b : Expr) (t : ℝ) : (a*b).val t = a.val t*b.val t := rfl
theorem val_unit (t : ℝ) : unit.val t = 1 := rfl
theorem val_point (t : ℝ) : point.val t = t := rfl
theorem val_mix (u v : Wire) (P : Expr) (t : ℝ) :
    (mix u v P).val t = u.value*(1-P.val t)+v.value*P.val t := rfl

theorem positive_at (t₀ : 0 ≤ t) (t₁ : t ≤ 1) (g : a.code.good = true) :
    0 < a.val t := (a.yes t).pos t₀ t₁ g

def evaluate (t : ℝ) (u : Knot Expr) : Knot ℝ := ⟨u.p.val t,u.d.val t,u.s.val t⟩

theorem eval_knots (C H M g : Expr) (n : ℕ) (a : Expr) (t : ℝ) :
    evaluate t (knots C H M g n a) =
      knots (C.val t) (H.val t) (M.val t) (g.val t) n (a.val t) := by
  induction n generalizing a with
  | zero => simp [evaluate,knots,val_one,val_zero]
  | succ n ih =>
    have h := ih (C+H*a)
    rw [val_add,val_mul] at h
    rw [knots,knots]
    dsimp only [evaluate]
    rw [← h]
    rfl

#print axioms positive_at
#print axioms eval_knots
end Erdos1020.Slice.LinkPrice.Homogeneous
