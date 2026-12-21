import Erdos1020General.RuleInsertion

/-! An alternating monomial sum in the deleted label and a second label of the upper row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.difference (v : Book n m r) (priced : Bool) (p : List ℕ) (i j : ℕ) :=
  if j = 0 then v.deletion priced (i::p) 0 - v.deletion priced p i
  else 1/(r:ℝ) * (v.deletion priced (i::p) j - v.deletion priced (j::p) i)

def cross (i j : ℕ) (a b : ℝ) := b^i*a^j-b^j*a^i

def Setup.flow (u : Setup n m r) (priced : Bool) (p : List ℕ) (Q : ℝ → ℝ → ℝ) :=
  JointAvg r (fun X Y => u.H Y * u.factor priced X *
    (monomial u.c p X * ∑ j ∈ X, Q (diff u.c X Y) (u.c j)))

theorem flow_change (u : Setup n m r) (priced : Bool) (p : List ℕ) (i j : ℕ) :
    u.flow priced p (cross i j) =
      u.removed priced (i::p) j - u.removed priced (j::p) i := by
  rw [Setup.flow,Setup.removed,Setup.removed,← JointAvg.sub]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [mono_cons,cross,sum_sub_distrib,← sum_mul,power]
  ring

theorem no_power (u : Setup n m r) (priced : Bool) (p : List ℕ) (i : ℕ) :
    u.removed priced (0::p) i = r * u.removed priced p i := by
  rw [Setup.removed,Setup.removed,← JointAvg.scale]
  refine JointAvg.congr fun X hx Y _ => ?_
  simp only [mono_cons,power,pow_zero,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hx).2]
  ring

theorem Admissible.difference (h : Admissible u z) (priced : Bool) (p : List ℕ)
    (i j : ℕ) (hi : i ≠ 0) :
    u.book.difference priced p i j = u.flow priced p (cross i j) := by
  have hr := h.frame.hr
  rw [Book.difference,flow_change]
  by_cases e : j = 0
  · subst j
    rw [ite_eq_left rfl,h.deletion,h.deletion,no_power,ite_eq_left rfl,ite_eq_right hi,one_mul]
  rw [ite_eq_right e,h.deletion,h.deletion,ite_eq_right e,ite_eq_right hi,← mul_sub]
  field_simp

theorem flow_add (u : Setup n m r) (t : Bool) (p : List ℕ) (f g : ℝ → ℝ → ℝ) :
    u.flow t p f + u.flow t p g = u.flow t p (fun a b => f a b + g a b) := by
  simp only [Setup.flow,sum_add_distrib,mul_add,JointAvg.add]

theorem flow_sub (u : Setup n m r) (t : Bool) (p : List ℕ) (f g : ℝ → ℝ → ℝ) :
    u.flow t p f - u.flow t p g = u.flow t p (fun a b => f a b - g a b) := by
  simp only [Setup.flow,sum_sub_distrib,mul_sub,JointAvg.sub]

theorem flow_scale (u : Setup n m r) (t : Bool) (p : List ℕ) (f : ℝ → ℝ → ℝ) (s : ℝ) :
    s * u.flow t p f = u.flow t p (fun a b => s * f a b) := by
  rw [Setup.flow,Setup.flow,← JointAvg.scale]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [← mul_sum]
  ring

theorem flow_pair (u : Setup n m r) (t : Bool) (p : List ℕ) (hr : 1 ≤ r)
    (q : ℝ → ℝ → ℝ) :
    u.flow t p (fun a b => (b-a)*q a b) = avg (space r (Fin n)) fun X =>
      (∑ i ∈ X, ∑ j ∈ X, u.factor t X * flux u.H u.c X i j *
        (monomial u.c p X * q (u.c i) (u.c j))) / r := by
  refine avg_congr fun X hx => ?_
  rw [delete_avg hr (mem_powersetCard.mp hx).2]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [diff_erase _ hi,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [flux]
  ring

#print axioms flow_change
#print axioms Admissible.difference
#print axioms flow_pair
end Erdos1020.Slice.Traces.Moments
