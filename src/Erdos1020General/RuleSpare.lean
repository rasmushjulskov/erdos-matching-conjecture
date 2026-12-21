import Erdos1020General.RuleBook

/-! The normalized deletion moment with and without the slack field. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Setup.factor (u : Setup n m r) (priced : Bool) (X : Row n) :=
  if priced then slack m r u.G u.H X else 1

def Setup.slot (u : Setup n m r) (priced : Bool) (p : List ℕ) (j : ℕ) :=
  JointAvg r (fun X Y => (u.H Y * u.factor priced X) * (monomial u.c p Y * diff u.c X Y ^ j))

def Book.insertField (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  (v.allPower j * v.field .h .U p - v.field .h .U (j::p) -
    v.raw .h p * (v.offset * inflation n r * v.S j - v.S (j+1) / rate n r) +
    v.kernel p j) / ((m:ℝ)-1)

def Book.insertRaw (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  (v.allPower j * v.raw .h p - v.raw .h (j::p)) / (m:ℝ)

theorem read_field_diff (u : Setup n m r) (p : List ℕ) (j : ℕ) :
    power u.c j univ * u.book.field .h .U p - u.book.field .h .U (j::p) =
      JointAvg r (fun X Y => u.H Y * monomial u.c p Y *
        (power u.c j univ - power u.c j Y) * slack m r u.G u.H X) := by
  rw [h_field,h_field,← JointAvg.scale,← JointAvg.sub]
  refine JointAvg.congr fun X _ Y _ => ?_
  rw [mono_cons]
  ring

theorem read_diff_slot (hr : 1 ≤ r) (u : Setup n m r) (p : List ℕ) (j : ℕ) :
    u.slot true p j = JointAvg r (fun X Y => u.H Y * monomial u.c p Y *
      (power u.c j X - power u.c j Y) * slack m r u.G u.H X) := by
  refine JointAvg.congr fun X hx Y hy => ?_
  rw [power_change u.c hr hx hy]
  simp only [Setup.factor,↓reduceIte]
  ring

theorem Admissible.insert_field (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.insertField p j = r * u.slot true p j := by
  have hm := h.frame.hm
  have hr := h.frame.hr
  have l : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  rw [Book.insertField,h.read_all,read_field_diff,h_raw _ _ h.frame.within.le,
    h.read_offset,read_kernel,read_diff_slot (by omega),div_eq_iff (sub_pos.mpr l).ne',
    mul_comm _ ((m:ℝ)-1),← mul_assoc,← spare_count hm (by omega) h.frame.ground]
  have e := contraction (k := m) (G := u.G) (H := u.H) (by omega : 2 ≤ r)
    h.frame.room_all (fun i => u.c i^j) (fun Y => u.H Y * monomial u.c p Y)
  have f : inflation n r * u.book.S j = (r:ℝ)/n * power u.c j univ := by
    rw [read_S,powMass,← mul_assoc,inflate_kap (by omega) h.frame.within]
    rfl
  rw [mul_assoc (avgSlack _ _ _ _),f,← mul_assoc (avgSlack _ _ _ _),read_S,powMass]
  simp only [pow_succ]
  exact e.symm

theorem Admissible.insert_raw (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.insertRaw p j = r * u.slot false p j := by
  have hm := h.frame.hm
  have hr := h.frame.hr
  have hn := h.frame.within
  have pop := h.frame.ground
  rw [Book.insertRaw,h.read_all,h_raw _ _ hn.le,h_raw _ _ hn.le,
    div_eq_iff (by positivity : (m:ℝ) ≠ 0),mul_comm _ (m:ℝ),← mul_assoc,
    Setup.slot,JointAvg,space,inside_pair (by omega : 1 ≤ r) (by simpa using hn.le)]
  unfold mean space
  rw [← avg_mul_left,← avg_sub,← avg_mul_left]
  refine avg_congr fun Y hy => ?_
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hy
  have card : (univ \ Y).card = m*r := by
    rw [card_sdiff_of_subset le,sz,card_univ,Fintype.card_fin]
    rw [Nat.succ_mul] at pop
    omega
  have off (i) (hi : i ∈ (univ \ Y)) : diff u.c (insert i Y) Y = u.c i := by
    rw [diff,lin,sum_insert (mem_sdiff.mp hi).2,lin]; ring
  simp only [Setup.factor,Bool.false_eq_true,↓reduceIte,mul_one,avg_mul_left,mono_cons]
  rw [avg_congr (fun i hi => congrArg (· ^ j) (off i hi))]
  change _ = _ * (_ * (_ * (power u.c j (univ \ Y) / ((univ \ Y).card:ℝ))))
  rw [power_diff le,card,Nat.cast_mul]
  field_simp

#print axioms Admissible.insert_field
#print axioms Admissible.insert_raw
end Erdos1020.Slice.Traces.Moments
