import Erdos1020General.LinkPriceKnotForm

/-! The profit test in homogeneous degree twelve. The factor unit has
degree one and real value one. It aligns the three components of the fee. -/

noncomputable section
namespace Erdos1020.Slice.LinkPrice.Homogeneous
open Traces.Pencil.Calc Traces.Outer.Test
open scoped Arithmetic
variable {z : Axis Wire} {u : Tariff Wire} {d : Burden Wire} {c : LineData Wire} {t : ℝ}

def linear (P : Expr) := (P+const (9/25)*unit)*const (5/6)
def above (d : Burden Wire) (P : Expr) := mix d.Eo d.Ei P
def complement (z : Axis Wire) (P : Expr) := unit-const z.h*P*const (1/2)

def charges (z : Axis Wire) (d : Burden Wire) (P a A S : Expr) :=
  linear P*(const (14/25)*const d.kc*A*unit+
    const z.L*S*const d.kd*complement z P*unit)+
    P*(const d.J*(A-a*const z.l*S)+const z.L*S*above d P)*unit+
    const z.L*S*const d.ke*unit*unit*unit

def profitTest (z : Axis Wire) (c : LineData Wire) (u : Tariff Wire) (d : Burden Wire)
    (P : Expr) :=
  let v := step z u P
  let A := start z u P
  const c.G*A*unit*unit+P*(const z.l*v.d-shift u P*A-const c.mu*A*unit+
    const z.X*const c.t*P*A)-const z.X*charges z d P (origin z u P) A v.s

theorem val_linear (P : Expr) (t : ℝ) : (linear P).val t = tangent (P.val t) := by
  change (P.val t+9/25*1)*(5/6) = _
  unfold tangent
  ring

theorem val_complement (z : Axis Wire) (P : Expr) (t : ℝ) :
    (complement z P).val t = 1-z.read.h*P.val t/2 := by
  change 1-z.read.h*P.val t*(1/2) = _
  ring

theorem val_above (d : Burden Wire) (P : Expr) (t : ℝ) :
    (above d P).val t = d.read.extra (P.val t) := rfl

theorem val_charges (z : Axis Wire) (d : Burden Wire) (P a A S : Expr) (t : ℝ) :
    (charges z d P a A S).val t =
      clearedFee z.read d.read (P.val t) (a.val t) (A.val t) (S.val t) := by
  simp only [charges,val_mul,val_add,val_sub,val_unit,mul_one,val_linear,val_above,val_complement]
  rfl

theorem profit_ok {p : Expr} (t₀ : 0 ≤ t) (t₁ : t ≤ 1)
    (g : (profitTest z c u d p).code.good = true) :
    let v := u.read.steps z.read (p.val t)
    let A := u.read.numerator z.read (p.val t)
    0 < advance z.read c.read d.read (p.val t) (u.read.knot z.read (p.val t))
      (u.read.q (p.val t)) A v.s v.d := by
  have w := positive_at (a := profitTest z c u d p) t₀ t₁ g
  simp only [profitTest,val_add,val_mul,val_sub,val_unit,mul_one,val_charges,val_num,
    val_origin,val_shift] at w
  dsimp only
  rw [← val_step]
  exact w

#print axioms val_charges
#print axioms profit_ok
end Erdos1020.Slice.LinkPrice.Homogeneous
