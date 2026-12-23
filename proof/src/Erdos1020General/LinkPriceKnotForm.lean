import Erdos1020General.LinkPriceExpression
import Erdos1020General.LinkPriceClear

/-! Give the constant in the affine recursion degree one and the
second-moment bound degree two. Each step then preserves homogeneity. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice.Homogeneous
open Traces.Pencil.Calc Traces.Outer.Test
open scoped Arithmetic
variable {z : Axis Wire} {u : Tariff Wire} {d : Burden Wire} {c : LineData Wire} {t : ℝ}

def shift (u : Tariff Wire) (p : Expr) := mix u.qo u.qi p
def origin (z : Axis Wire) (u : Tariff Wire) (p : Expr) :=
  (shift u p+mix u.zo u.zi p)*const (1/z.L)

def step (z : Axis Wire) (u : Tariff Wire) (p : Expr) :=
  knots (const u.C*unit) (const u.H) (const u.M*unit*unit)
    (const (1-z.L)) 5 (origin z u p)

def start (z : Axis Wire) (u : Tariff Wire) (p : Expr) :=
  let v := step z u p
  v.p+(origin z u p-shift u p)*v.s

def slopeTest (z : Axis Wire) (u : Tariff Wire) (d : Burden Wire) (p : Expr) :=
  const d.kv*start z u p-const z.L*(step z u p).s*unit

def shiftTest (z : Axis Wire) (u : Tariff Wire) (p : Expr) :=
  let v := step z u p
  let A := start z u p
  const (sqr (14/25))*A*A-v.s*(v.d-shift u p*A)

theorem val_shift (u : Tariff Wire) (p : Expr) (t : ℝ) :
    (shift u p).val t = u.read.q (p.val t) := rfl

theorem val_origin (z : Axis Wire) (u : Tariff Wire) (p : Expr) (t : ℝ) :
    (origin z u p).val t = u.read.knot z.read (p.val t) := by
  change (u.read.q (p.val t)+u.read.floor (p.val t))*(1/z.read.L) =
    (u.read.q (p.val t)+u.read.floor (p.val t))/z.read.L
  rw [one_div,div_eq_mul_inv]

theorem val_step (z : Axis Wire) (u : Tariff Wire) (p : Expr) (t : ℝ) :
    evaluate t (step z u p) = u.read.steps z.read (p.val t) := by
  rw [step,eval_knots,val_origin,val_mul,val_unit,mul_one,val_mul,val_mul,val_unit,mul_one,mul_one]
  rfl

theorem val_num (z : Axis Wire) (u : Tariff Wire) (p : Expr) (t : ℝ) :
    (start z u p).val t = u.read.numerator z.read (p.val t) := by
  dsimp only [start,Tariff.numerator]
  rw [val_add,val_mul,val_sub,val_origin,val_shift,← val_step]
  rfl

theorem slope_ok {p : Expr} (t₀ : 0 ≤ t) (t₁ : t ≤ 1) (g : (slopeTest z u d p).code.good = true) :
    0 < d.read.kv*u.read.numerator z.read (p.val t)-z.read.L*(u.read.steps z.read (p.val t)).s := by
  have v := positive_at (a := slopeTest z u d p) t₀ t₁ g
  rw [slopeTest,val_sub,val_mul,val_num,val_mul,val_unit,mul_one] at v
  rw [← val_step]
  exact v

theorem shift_ok {p : Expr} (t₀ : 0 ≤ t) (t₁ : t ≤ 1) (g : (shiftTest z u p).code.good = true) :
    let v := u.read.steps z.read (p.val t)
    let A := u.read.numerator z.read (p.val t)
    0 < (14/25)^2*A^2-v.s*(v.d-u.read.q (p.val t)*A) := by
  have w := positive_at (a := shiftTest z u p) t₀ t₁ g
  dsimp only [shiftTest] at w
  simp only [val_sub,val_mul,val_num,val_shift] at w
  dsimp only
  rw [← val_step,sq (u.read.numerator ..),← mul_assoc _ (u.read.numerator ..)]
  exact w

#print axioms val_step
#print axioms val_num
#print axioms slope_ok
#print axioms shift_ok
end Erdos1020.Slice.LinkPrice.Homogeneous
