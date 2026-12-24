import Erdos1020General.CertScores

/-! Integer factors for the lower-triangular layout. Each unrestricted equality
multiplier and each Gram entry uses the same scale. The prover checks every
entry of every block, including weights of rows with no nonzero coefficient. -/

open Finset
namespace Erdos1020.Slice.SignWitness
open Certificate

/-- Two naturals represent their difference. No normalization is required. -/
structure Z where
  p : ℕ
  n : ℕ

namespace Z

def zero : Z := ⟨0,0⟩
def add (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def mul (a b : Z) : Z := ⟨a.p*b.p + a.n*b.n, a.p*b.n + a.n*b.p⟩
def scale (k : ℕ) (a : Z) : Z := ⟨k*a.p,k*a.n⟩
def absN (a : Z) := a.p - a.n + (a.n - a.p)
def negative (a : Z) := decide (a.p < a.n)
def same (a b : Z) := a.p + b.n == b.p + a.n
noncomputable def val (a : Z) : ℝ := (a.p : ℝ) - a.n

@[simp] theorem val_zero : zero.val = 0 := by simp [zero,val]

@[simp] theorem val_add (a b : Z) : (a.add b).val = a.val + b.val := by
  simp only [add,val,Nat.cast_add]
  ring

@[simp] theorem val_mul (a b : Z) : (a.mul b).val = a.val * b.val := by
  simp only [mul,val,Nat.cast_add,Nat.cast_mul]
  ring

@[simp] theorem val_scale (k : ℕ) (a : Z) : (a.scale k).val = k * a.val := by
  simp only [scale,val,Nat.cast_mul,mul_sub]

theorem abs_cast (a : Z) : (a.absN : ℝ) = |a.val| := by
  rcases Nat.le_total a.p a.n with h|h
  · rw [absN,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,val,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [absN,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,val,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

@[simp] theorem negative_iff (a : Z) : a.negative = true ↔ a.val < 0 := by
  simp only [negative,decide_eq_true_eq,val,sub_neg,Nat.cast_lt]

theorem eq_val {a b : Z} (h : a.same b = true) : a.val = b.val := by
  have t := beq_iff_eq.mp h
  have e : (a.p : ℝ) + b.n = (b.p : ℝ) + a.n := by exact_mod_cast t
  exact sub_eq_sub_iff_add_eq_add.mpr e

def sum (f : ℕ → Z) : ℕ → Z
  | 0 => zero
  | n+1 => (sum f n).add (f n)

theorem val_sum (f : ℕ → Z) (n : ℕ) :
    (sum f n).val = ∑ i : Fin n, (f i.val).val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i).val)]
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,val_add,ih,sum_range_succ]

end Z

abbrev Factor := ℕ → ℕ → Z

def dot (R : Factor) (d i j : ℕ) :=
  Z.sum (fun t => (R i t).mul (R j t)) d

def block (w : ℕ → Z) (o d : ℕ) (R : Factor) : Bool :=
  (List.range d).all fun i => (List.range (i+1)).all fun j =>
    (w (o + (tri i+j))).same ((dot R d i j).scale (if j < i then 2 else 1))

def factors (w : ℕ → Z) (o : ℕ) : List ℕ → List Factor → Bool
  | [], [] => true
  | d :: ds, R :: rs => block w o d R && factors w (o+tri d) ds rs
  | _, _ => false

noncomputable def realVec (n : ℕ) (w : ℕ → Z) (i : Fin n) : ℝ := (w i.val).val
noncomputable def realFactor (d : ℕ) (R : Factor) (i j : Fin d) : ℝ := (R i.val j.val).val

theorem dot_val (R : Factor) {d : ℕ} (i j : Fin d) :
    (dot R d i.val j.val).val = gram (realFactor d R) i j := by
  simp only [dot,Z.val_sum,Z.val_mul,gram,realFactor]

theorem tri_lt {i j d : ℕ} (hj : j ≤ i) (hi : i < d) : tri i + j < tri d := by
  have h : Monotone tri := monotone_nat_of_le_succ (fun x => by rw [tri_step]; omega)
  exact lt_of_lt_of_le (by rw [tri_step]; omega) (h (show i+1 ≤ d from hi))

variable {o n d : ℕ} {w : ℕ → Z} {R : Factor}

theorem block_sound (size : o+tri d ≤ n) (h : block w o d R = true) :
    Represents (readAt (realVec n w)) o d (realFactor d R) := by
  intro i j hj
  have le : j.val ≤ i.val := hj
  have lt : o + (tri i.val+j.val) < n := by
    have := tri_lt le i.isLt
    omega
  simp only [block,List.all_eq_true,List.mem_range] at h
  have e := Z.eq_val (h i.val i.isLt j.val (Nat.lt_succ_of_le le))
  rw [Z.val_scale,dot_val] at e
  rw [matrix.lower _ _ _ _ _ hj,readAt,dite_eq_left lt,triangular]
  change (w _).val = _
  rcases hj.eq_or_lt with rfl|a
  · simpa only [lt_self_iff_false,↓reduceIte,Nat.cast_one,one_mul] using e
  have b : j.val < i.val := a
  simpa only [b,a,↓reduceIte,Nat.cast_ofNat] using e

theorem factors_sound {ds : List ℕ} {rs : List Factor} (size : o+extent ds ≤ n)
    (h : factors w o ds rs = true) : Factored (readAt (realVec n w)) o ds := by
  induction ds generalizing o rs with
  | nil => exact True.intro
  | cons d ds ih =>
    cases rs with
    | nil => simp [factors] at h
    | cons R rs =>
      rw [factors,Bool.and_eq_true] at h
      rw [extent] at size
      exact ⟨⟨realFactor d R,block_sound (by omega) h.1⟩,ih (by omega) h.2⟩

#print axioms block_sound
#print axioms factors_sound
end Erdos1020.Slice.SignWitness
