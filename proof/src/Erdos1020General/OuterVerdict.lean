import Erdos1020General.OuterQuadratic
import Erdos1020General.OuterWire

/-! Check the proposed slope and a supporting line for the scalar test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Pencil.Calc
namespace Test

open EndTest
variable {q : Quota Wire} {P g : Wire} {c : Choice Wire}

def values (q : Quota Wire) : Quota ℝ :=
  ⟨q.nu.value,q.d0.value,q.eps.value,q.beta.value,q.err.value,q.lam.value,
   q.Z.value,q.extra.value,q.f.value,q.mass.value,q.b.value,q.cap.value⟩

def factors (c : Choice Wire) : Choice ℝ :=
  ⟨c.angle.value,c.k.value,c.u.value,c.t.value⟩

section
open scoped Arithmetic

def checkProper (q : Quota Wire) : Check :=
  0 <ₒ q.nu &&ₒ 0 ≤ₒ q.eps &&ₒ q.eps <ₒ q.d0 &&ₒ 0 ≤ₒ q.beta &&ₒ 0 <ₒ q.f &&ₒ
  0 <ₒ q.Z &&ₒ q.Z ≤ₒ q.lam &&ₒ 0 ≤ₒ q.extra &&ₒ 0 <ₒ q.b

def checkBase (q : Quota Wire) (P g : Wire) : Check :=
  let k := q.eps+q.lam*P
  0 <ₒ P &&ₒ q.f*g <ₒ 1-g &&ₒ k <ₒ 2*q.d0 &&ₒ
    (k ≤ₒ q.d0 ||ₒ sqr k*q.f <ₒ 4*q.nu*P*(2*(1-g)-q.f*g))

def checkSlope (q : Quota Wire) (P g : Wire) (c : Choice Wire) : Check :=
  let k := q.eps+q.lam*P
  let a := c.angle
  c.k ≤ₒ 0 ||ₒ (0 <ₒ a &&ₒ c.k*q.b ≤ₒ a*((1-g)-q.f*(q.mass+a)) &&ₒ
    ((q.d0 ≤ₒ k &&ₒ q.d0*(k-q.d0) ≤ₒ P*(a-g)*q.nu) ||ₒ
     (k ≤ₒ q.d0 &&ₒ (a*(k-q.d0) ≤ₒ P*(a-g)*q.Z ||ₒ
       (0 <ₒ q.cap &&ₒ k-q.d0 ≤ₒ P*(a-g)*q.cap)))))

def checkLine (q : Quota Wire) (P g : Wire) (c : Choice Wire) : Check :=
  let k := q.eps+q.lam*P
  let s := q.f*((1-g)-2*q.b*P)
  let m := P*(1-g)*((1-g)*(1+q.extra)-q.f*g)+(s-c.u)*c.k
  let h := (s-c.u)*q.d0+q.beta*c.k-q.f*(1-g)*k-P*(q.beta*g+q.err)
  let n := q.beta*(q.d0-q.eps)+c.u*q.nu
  0 ≤ₒ c.u &&ₒ c.u ≤ₒ s &&ₒ 0 ≤ₒ n &&ₒ 0 <ₒ h+2*c.t*n &&ₒ
    (0 ≤ₒ m-sqr c.t*n ||ₒ (0 <ₒ q.cap &&ₒ 0 <ₒ h+2*c.t*n+(m-sqr c.t*n)*q.cap))

def checkEnd (q : Quota Wire) (P g : Wire) (c : Choice Wire) : Check :=
  checkBase q P g &&ₒ checkSlope q P g c &&ₒ checkLine q P g c

end

theorem proper (h : (checkProper q).claim) : Proper (values q) := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  exact ⟨a,b,c,d,e,f,g,i,j⟩

theorem verdict (h : (checkEnd q P g c).claim) :
    Verdict (values q) P.value g.value (factors c) := by
  obtain ⟨⟨a,b,d,e⟩,s,u,t,l⟩ := h
  exact ⟨⟨a,b,d,e⟩,s,u,t,l⟩

end Test

#print axioms Test.proper
#print axioms Test.verdict
end Erdos1020.Slice.Traces.Outer
