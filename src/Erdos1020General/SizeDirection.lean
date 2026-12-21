import Erdos1020General.SizeIntegral

/-! Second moments of the twelve conditional features in certificate order. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable {c : Fin n → ℝ} {C V : ℝ} {A : ℕ → ℝ}

inductive Mode where
  | plain | tested | hit
  deriving DecidableEq, Repr

def Mode.toDirection (k : Mode) (f : Row n → ℝ) : Direction n :=
  match k with
  | .plain => .p f
  | .tested => .t f
  | .hit => .h f

def Mode.rank (k : Mode) (r : ℕ) := match k with
  | .hit => r-1
  | _ => r

def code (i : Fin 12) : Mode × List ℕ :=
  ![(.plain,[1]),(.plain,[2]),(.plain,[3]),(.tested,[]),(.hit,[]),(.hit,[1]),
    (.hit,[1,1]),(.tested,[1]),(.tested,[2]),(.tested,[3]),(.hit,[2]),(.tested,[1,1])] i

def degree (i : Fin 12) := (code i).2.sum

theorem code_size (i : Fin 12) :
    (∀ d ∈ (code i).2, 1 ≤ d) ∧ degree i ≤ 4 := by
  fin_cases i <;> decide +kernel

theorem code_eq (c : Fin n → ℝ) (i : Fin 12) :
    (code i).1.toDirection (monomial c (code i).2) = directions c i := by
  have one : power c 1 = lin c := by ext X; simp [power,lin]
  fin_cases i <;> simp [code,Mode.toDirection,directions,sq] <;> funext X <;> simp [monomial,one]

theorem square_mul {a x : ℝ} (h : 0 ≤ a ∧ a ≤ 1) : (a*x)^2 ≤ x^2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [h.1,h.2])

theorem square_lift (hn : r ≤ n) (f : Row n → ℝ) :
    ip r (nested (r-1) f) (nested (r-1) f) ≤ mean (r-1) (fun Y => f Y^2) := by
  rw [← lower_identity hn]
  refine avg_mono fun X hx => ?_
  have ne := powersetCard_nonempty.mpr (show r-1 ≤ X.card by
    rw [(mem_powersetCard.mp hx).2]; omega)
  have z := cauchy (layer (r-1) X) f (fun _ => 1)
  simp only [mul_one,one_pow,avg_const ne] at z
  exact (sq _).symm.le.trans z

theorem Mode.norm (k : Mode) (p : Frame m r M T) (o : Pair (m+1) r G H) (f : Row n → ℝ) :
    let b := (k.toDirection f).onRow m r G H
    ip r b b ≤ mean (k.rank r) (fun X => f X^2) := by
  have hr := p.hr
  cases k with
  | plain => exact avg_mono fun X _ => (sq (f X)).symm.le
  | tested =>
    refine avg_mono fun X hx => ?_
    exact (sq _).symm.le.trans (square_mul (o.blend_prob (by omega) m p.hm X hx))
  | hit =>
    refine (square_lift p.within.le (fun Y => H Y*f Y)).trans ?_
    exact avg_mono fun Y _ => square_mul (o.range Y)

theorem direction_size (p : Frame m r M T) (o : Pair (m+1) r G H)
    (h : Limits r (label m r G H) C V) (q : Table C (5/4*V) A) (i : Fin 12) :
    ip r (jointRows m r G H i) (jointRows m r G H i) ≤ A (2*degree i) := by
  rw [jointRows,← code_eq]
  have k := code_size i
  have le : (code i).1.rank r ≤ r := by cases (code i).1 <;> simp [Mode.rank]
  exact ((code i).1.norm p o _).trans (h.local_l2 q p.within.le le _ k.1 k.2)

#print axioms code_size
#print axioms code_eq
#print axioms square_lift
#print axioms Mode.norm
#print axioms direction_size
end Erdos1020.Slice.Traces.Moments
