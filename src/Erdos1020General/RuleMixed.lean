import Erdos1020General.RuleObserve

/-! Remove the mixed term by a field product or a joint disjoint correlation. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.move (v : Book n m r) (i j : Fin 12) := v.get (.move (max i j) (min i j))
def Book.first (v : Book n m r) (i j : Fin 12) := v.get (.first (max i j) (min i j))

theorem Admissible.read_move (h : Admissible u z) (i j : Fin 12) :
    u.book.move i j =
      ip r (D r (jointRows m r u.G u.H i)) (jointRows m r u.G u.H j) := by
  have hr := h.frame.hr
  rcases le_total j i with w|w
  · rw [Book.move,max_eq_left w,min_eq_right w]; rfl
  rw [Book.move,max_eq_right w,min_eq_left w,D_symmetric (by omega) h.frame.within]
  rfl

theorem read_first (u : Setup n m r) (i j : Fin 12) :
    u.book.first i j =
      linearGram r (jointRows m r u.G u.H i) (jointRows m r u.G u.H j) := by
  rcases le_total j i with w|w
  · rw [Book.first,max_eq_left w,min_eq_right w]; rfl
  rw [Book.first,max_eq_right w,min_eq_left w]
  exact comm _ _ _

theorem mixed_two (u : Setup n m r) (p : List ℕ) (j : ℕ) :
    u.book.kernel p j = (upWeight m r *
      ip r (secondField r (fun Y => u.H Y * monomial u.c p Y)) (u.row .p [j]) -
      ip r (secondField r (fun Y => u.H Y * monomial u.c p Y)) (u.row .t [j])) /
        lowWeight (m+1) r := by
  rw [read_kernel,mixed]
  congr 1
  unfold ip dot
  rw [← avg_mul_left,← avg_sub]
  refine avg_congr fun X _ => ?_
  simp only [Setup.row,mono_single,power,lin]
  ring

theorem mixed_nil (u : Setup n m r) (j : ℕ) :
    u.book.kernel [] j = (upWeight m r * u.book.field .p .J [j] -
        u.book.field .t .J [j]) / lowWeight (m+1) r := by
  rw [mixed_two,row_field,row_field]
  simp only [Charge.value,monomial,List.map_nil,List.prod_nil,mul_one]

def Book.hitPower (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  v.raw .h (j::p) + 1/(r:ℝ) * v.insertRaw p j

def Book.hitCov (v : Book n m r) (p : List ℕ) (j : ℕ) :=
  v.hitPower p j - v.raw .h p * v.raw .p [j]

theorem Admissible.hit_power (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.hitPower p j = ip r (u.row .h p) (u.row .p [j]) := by
  have hr := h.frame.hr
  have b : 1/(r:ℝ)*(r:ℝ)=1 := by field_simp
  rw [Book.hitPower,h.insert_raw,← mul_assoc,b,one_mul,h_raw',Setup.slot,← JointAvg.add]
  calc
    _ = JointAvg r (fun X Y => u.H Y * monomial u.c p Y * power u.c j X) := by
      refine JointAvg.congr fun X hx Y hy => ?_
      rw [power_change u.c (by omega) hx hy,mono_cons]
      simp only [Setup.factor,Bool.false_eq_true,↓reduceIte]
      ring
    _ = _ := by
      simp only [JointAvg,avg_mul_right,ip,dot,Setup.row,nested,mono_single]

theorem Admissible.hit_cov (h : Admissible u z) (p : List ℕ) (j : ℕ) :
    u.book.hitCov p j =
      ip r (secondField r (fun Y => u.H Y * monomial u.c p Y)) (u.row .p [j]) := by
  have hr := h.frame.hr
  rw [Book.hitCov,h.hit_power,row_mean,row_mean,second_eq h.frame.within.le,← row_hit_pow]
  have e : u.row .p [j] = lin (fun i => u.c i^j) := by
    change monomial u.c [j] = _
    rw [mono_single]
    rfl
  rw [e,disjoint_lin (by omega) h.frame.room_all]
  rfl

theorem Admissible.mixed_joint (h : Admissible u z)
    (p : List ℕ) (j : ℕ) (a b : Fin 12) (ea : code a = (.hit,p)) (eb : code b = (.tested,[j])) :
    u.book.kernel p j = (upWeight m r * u.book.hitCov p j - u.book.move a b) / lowWeight (m+1) r := by
  rw [mixed_two,h.hit_cov,h.read_move,← code_row,← code_row,coded,ea,coded,eb,
    second_eq h.frame.within.le]
  rfl

#print axioms Admissible.read_move
#print axioms read_first
#print axioms mixed_nil
#print axioms Admissible.hit_power
#print axioms Admissible.hit_cov
#print axioms Admissible.mixed_joint
end Erdos1020.Slice.Traces.Moments
