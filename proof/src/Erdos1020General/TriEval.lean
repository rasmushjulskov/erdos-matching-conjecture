import Erdos1020General.TriPoly
import Erdos1020General.TriForm

/-! Vectors and triangular quadratic forms with coefficients in a computable ring,
and the evaluation of `form` through them. -/

set_option linter.unusedSectionVars false
namespace Erdos1020.Tri

structure Ve (A : Type) where
  l : List A
/-- Row `i` lists the coefficients of `t i * t j`, `j ≥ i`. -/
structure Qf (A : Type) where
  l : List (List A)

section
variable {A : Type} [Add A] [Mul A]
def ladd : List A → List A → List A
  | [], b => b
  | a, [] => a
  | a :: u, b :: v => (a+b) :: ladd u v
def cross (a b : A) : List A → List A → List A
  | [], v => v.map (a * ·)
  | u :: us, [] => b*u :: cross a b us []
  | u :: us, v :: vs => (b*u + a*v) :: cross a b us vs
def outer (c : A) : List A → List A → List (List A)
  | a :: u, b :: v => (c*(a*b) :: cross (c*a) (c*b) u v) :: outer c u v
  | _, _ => []
def tadd : List (List A) → List (List A) → List (List A)
  | [], b => b
  | a, [] => a
  | a :: u, b :: v => ladd a b :: tadd u v
instance : Add (Ve A) := ⟨fun a b => ⟨ladd a.l b.l⟩⟩
instance : SMul A (Ve A) := ⟨fun c a => ⟨a.l.map (c * ·)⟩⟩
instance : Add (Qf A) := ⟨fun a b => ⟨tadd a.l b.l⟩⟩
def prV (c : A) (a b : Ve A) : Qf A := ⟨outer c a.l b.l⟩
end

noncomputable section
def dot {A : Type} (e : A → ℝ) : List A → List ℝ → ℝ
  | a :: u, t :: ts => e a * t + dot e u ts
  | _, _ => 0
def qv {A : Type} (e : A → ℝ) : List (List A) → List ℝ → ℝ
  | a :: M, t :: ts => t * dot e a (t :: ts) + qv e M ts
  | _, _ => 0

variable {A : Type} [Add A] [Mul A] [Neg A] [Zero A] [One A] {e : A → ℝ} (h : IsEv e)
include h
theorem dot_ladd : ∀ u v t, dot e (ladd u v) t = dot e u t + dot e v t
  | [], v, t => by simp [ladd, dot]
  | a :: u, [], t => by simp [ladd, dot]
  | a :: u, b :: v, [] => by simp [dot]
  | a :: u, b :: v, t :: ts => by simp only [ladd, dot, h.add, dot_ladd u v ts]; ring
theorem dot_smul (c) : ∀ u t, dot e (u.map (c * ·)) t = e c * dot e u t
  | [], t => by simp [dot]
  | a :: u, [] => by simp [dot]
  | a :: u, t :: ts => by simp only [List.map, dot, h.mul, dot_smul c u ts]; ring
theorem dot_cross (a b) : ∀ u v t, dot e (cross a b u v) t = e a * dot e v t + e b * dot e u t
  | [], v, t => by simp only [cross, dot_smul h, dot]; ring
  | u :: us, [], [] => by simp [dot]
  | u :: us, v :: vs, [] => by simp [dot]
  | u :: us, [], t :: ts => by
    simp only [cross, dot, h.mul, dot_cross a b us [] ts]; ring
  | u :: us, v :: vs, t :: ts => by
    simp only [cross, dot, h.mul, h.add, dot_cross a b us vs ts]; ring
theorem qv_outer (c) : ∀ u v t, qv e (outer c u v) t = e c * (dot e u t * dot e v t)
  | [], v, t => by simp [outer, qv, dot]
  | a :: u, [], t => by simp [outer, qv, dot]
  | a :: u, b :: v, [] => by simp [outer, qv, dot]
  | a :: u, b :: v, t :: ts => by
    simp only [outer, qv, dot, h.mul, dot_cross h, qv_outer c u v ts]; ring
theorem qv_tadd : ∀ u v t, qv e (tadd u v) t = qv e u t + qv e v t
  | [], v, t => by simp [tadd, qv]
  | a :: u, [], t => by simp [tadd, qv]
  | a :: u, b :: v, [] => by simp [qv]
  | a :: u, b :: v, t :: ts => by
    simp only [tadd, qv, dot_ladd h, qv_tadd u v ts]; ring

def Wt.map {A B : Type} (e : A → B) (w : Wt A) : Wt B :=
  ⟨e w.fgg, e w.fgh, e w.fhh, e w.kgg, e w.kgh, e w.khh, e w.same, e w.spare, e w.a1, e w.a2, e w.a3, e w.a4,
   e w.b1, e w.b2, e w.b3, e w.b4, e w.b5, e w.b6, e w.c1, e w.c2, e w.c3, e w.c4, e w.wggg, e w.wggh,
   e w.wghg, e w.wghh, e w.whgg, e w.whgh, e w.whhg, e w.whhh, e w.q1, e w.q2, e w.q3, e w.I, e w.J⟩
def Sc.map {A B : Type} (e : A → B) (c : Sc A) : Sc B :=
  ⟨e c.one, e c.half, e c.D, e c.R, e c.bt, e c.sig, e c.bq, e c.bs, e c.mm, e c.mu, e c.xi, e c.kap,
   e c.kh, e c.s1, e c.s2, e c.s3⟩
def Co.map {V W : Type} (e : V → W) (y : Co V) : Co W :=
  ⟨e y.g, e y.h, e y.p, e y.q, e y.s, e y.k, e y.u1, e y.u2, e y.u3, e y.u4⟩

def rpr (c u v : ℝ) : ℝ := c * (u * v)

/-- Evaluating the computed form is the same as computing with the evaluated data. -/
theorem form_eval (w : Wt A) (c : Sc A) (y : Co (Ve A)) (t : List ℝ) :
    qv e (form prV w c y).l t =
      form rpr (w.map e) (c.map e) (y.map fun v => dot e v.l t) := by
  have a (u v : Ve A) : dot e (u+v).l t = dot e u.l t + dot e v.l t := dot_ladd h _ _ _
  have s (c : A) (v : Ve A) : dot e (c • v).l t = e c * dot e v.l t := dot_smul h _ _ _
  have q (u v : Qf A) : qv e (u+v).l t = qv e u.l t + qv e v.l t := qv_tadd h _ _ _
  have p (c : A) (u v : Ve A) : qv e (prV c u v).l t = rpr (e c) (dot e u.l t) (dot e v.l t) :=
    qv_outer h _ _ _ _
  simp only [form, fSingle, fPair, fGG, fGH, fHH, dGG, dGH, mGH, dHH, mHH, q, p, a, s, h.add, h.mul, h.neg,
    Wt.map, Sc.map, Co.map, smul_eq_mul]
end
#print axioms form_eval
end Erdos1020.Tri
