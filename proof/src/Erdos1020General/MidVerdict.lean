import Erdos1020General.MidSlice

/-! The rational test of one slice. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc

section
open scoped Arithmetic

def lineW (a b h : Wire) : Wire := a+(b-a)*h
def slopeW (q : Quota Wire) (g x : Wire) : Wire := x*((1-g)-q.f*(q.mass+x))/q.b
def headW (q : Quota Wire) (P g : Wire) (c : Strip Wire) : Wire :=
  q.f*((1-g)*(1-c.mu)-2*q.b*P)+c.tau
def rowMW (q : Quota Wire) (P g θ v : Wire) (c : Strip Wire) : Wire :=
  P*(1-g)*((1-g)*(1+q.extra)-q.f*((1-c.mu)*g+c.mu*θ))-c.tau*P*(g-θ)+(headW q P g c-c.u)*v+
    c.sg*P*θ
def rowHW (q : Quota Wire) (P g v : Wire) (c : Strip Wire) : Wire :=
  (headW q P g c-c.u)*q.d0+q.beta*v-(q.f*((1-g)*(1-c.mu))+c.tau)*(q.eps+q.lam*P)-
    P*(q.beta*g+q.err)-c.sg*P*q.Z
def rowNW (q : Quota Wire) (c : Strip Wire) : Wire := q.beta*(q.d0-q.eps)+c.u*q.nu
def lowW (q : Quota Wire) (P g v : Wire) (c : Strip Wire) : Wire :=
  rowHW q P g v c+2*c.t*rowNW q c
def highW (q : Quota Wire) (P g θ v : Wire) (c : Strip Wire) : Wire :=
  lowW q P g v c+(rowMW q P g θ v c-sqr c.t*rowNW q c)*q.cap

def bernW (a b c d : Wire) : Check :=
  0 <ₒ a &&ₒ 0 <ₒ d &&ₒ 0 <ₒ 18*b-9*c-5*a+2*d &&ₒ 0 <ₒ 18*c-9*b-5*d+2*a

def lowAtW (q : Quota Wire) (P0 P1 g0 g1 x : Wire) (c : Strip Wire) (h : Wire) : Wire :=
  lowW q (lineW P0 P1 h) (lineW g0 g1 h) (slopeW q (lineW g0 g1 h) x) c
def highAtW (q : Quota Wire) (P0 P1 g0 g1 θ x : Wire) (c : Strip Wire) (h : Wire) : Wire :=
  highW q (lineW P0 P1 h) (lineW g0 g1 h) θ (slopeW q (lineW g0 g1 h) x) c

def bernAt (e : Wire → Wire) : Check := bernW (e 0) (e (1/3)) (e (2/3)) (e 1)

def checkAllowed (c : Strip Wire) : Check :=
  0 ≤ₒ c.mu &&ₒ c.mu ≤ₒ 1 &&ₒ 0 ≤ₒ c.tau &&ₒ 0 ≤ₒ c.u &&ₒ 0 ≤ₒ c.sg

def checkCorners (q : Quota Wire) (P0 P1 g0 g1 t0 x0 x1 : Wire) (c : Strip Wire) : Check :=
  checkAllowed c &&ₒ c.u ≤ₒ headW q P0 g0 c &&ₒ c.u ≤ₒ headW q P1 g1 c &&ₒ
  bernAt (lowAtW q P0 P1 g0 g1 x0 c) &&ₒ bernAt (lowAtW q P0 P1 g0 g1 x1 c) &&ₒ
  bernAt (highAtW q P0 P1 g0 g1 t0 x0 c) &&ₒ bernAt (highAtW q P0 P1 g0 g1 c.t1 x1 c)

def testSlice (q : Quota Wire) (P0 P1 g0 g1 t0 : Wire) : Bool × Strip Wire → Bool
  | (true,c) => (checkCorners q P0 P1 g0 g1 t0 t0 c.t1 c).code
  | (false,c) => (c.al =ₒ 0 ||ₒ c.t1 ≤ₒ c.al).code && (checkCorners q P0 P1 g0 g1 t0 c.al c.al c).code
end

variable {q : Quota Wire} {P0 P1 g0 g1 t0 x0 x1 : Wire} {c : Strip Wire}

theorem bern_sound {e : Wire → Wire} {f : ℝ → ℝ} (h : (bernAt e).claim)
    (a : (e (Arithmetic.number 0)).value = f 0) (d : (e (Arithmetic.number 1)).value = f 1)
    (b : (e (Arithmetic.ratio (Arithmetic.number 1) (Arithmetic.number 3))).value = f (1/3))
    (c : (e (Arithmetic.ratio (Arithmetic.number 2) (Arithmetic.number 3))).value = f (2/3)) :
    Bern f := by
  obtain ⟨u,v,x,y⟩ := h
  unfold Bern
  rw [← a,← b,← c,← d]
  exact ⟨u,v,x,y⟩

set_option maxHeartbeats 4000000 in
theorem corners (h : (checkCorners q P0 P1 g0 g1 t0 x0 x1 c).claim)
    (a : Angles t0.value x0.value x1.value c.read) :
    Tested (values q) P0.value P1.value g0.value g1.value t0.value x0.value x1.value c.read := by
  obtain ⟨⟨a0,a1,a2,a3,a4⟩,b,d,e,f,i,j⟩ := h
  exact ⟨⟨a0,a1,a2,a3,a4⟩,a,b,d,bern_sound e rfl rfl rfl rfl,bern_sound f rfl rfl rfl rfl,
    bern_sound i rfl rfl rfl rfl,bern_sound j rfl rfl rfl rfl⟩

theorem tested {b : Bool} (h : testSlice q P0 P1 g0 g1 t0 (b,c) = true) :
    ∃ x y : ℝ, Tested (values q) P0.value P1.value g0.value g1.value t0.value x y c.read := by
  cases b with
  | true => exact ⟨_,_,corners ((checkCorners ..).sound h) (Or.inl ⟨rfl,rfl⟩)⟩
  | false =>
    rw [testSlice,Bool.and_eq_true] at h
    exact ⟨_,_,corners ((checkCorners ..).sound h.2) (Or.inr ⟨rfl,rfl,(either _ _).sound h.1⟩)⟩

#print axioms bern_sound
#print axioms corners
#print axioms tested
end Erdos1020.Slice.Traces.Outer.Test.Mid
