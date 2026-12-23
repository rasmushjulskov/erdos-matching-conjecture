import Erdos1020General.DyadDigits

/-! A zero test for an arbitrary finite sum of signed powers.
No division of the computed integer or polynomial interpolation is needed. -/

namespace Erdos1020.Stamp
open Dyad

def shift : ℕ := 56
def radix : ℕ := 2 ^ shift

def encode : Digits → ℤ
  | [] => 0
  | (i,x)::l => (x <<< (shift*i)) + encode l

theorem encode_cons (i : ℕ) (x : ℤ) (l : Digits) :
    encode ((i,x)::l) = x * (radix:ℤ)^i + encode l := by
  rw [encode,Int.shiftLeft_eq,pow_mul,radix,Nat.cast_pow,Nat.cast_ofNat]

theorem split_digit (l : Digits) :
    encode l = centre l + radix * encode (rest l) := by
  induction l with
  | nil => simp [encode,rest,centre]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    cases i with
    | zero => simp [encode_cons,rest,centre,ih,add_assoc]
    | succ i =>
      simp only [encode_cons,centre,rest,ih,pow_succ,ite_eq_right (Nat.succ_ne_zero _)]
      ring

theorem zero_step {l : Digits} (h : encode l = 0) (b : size l < radix) :
    centre l = 0 ∧ encode (rest l) = 0 := by
  have p := lt_of_le_of_lt (centre_bound l) b
  rw [split_digit] at h
  have e := eq_neg_of_add_eq_zero_left h
  rw [e,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at p
  have q : encode (rest l) = 0 := by
    by_contra v
    exact p.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr v))
  simp [q] at e
  exact ⟨e,q⟩

theorem zero_digits {l : Digits} (h : encode l = 0) (b : size l < radix)
    (f : ℕ → ℝ) : eval f l = 0 := by
  obtain ⟨n,k⟩ : ∃ n, Short n l := by
    clear h b
    induction l with
    | nil => exact ⟨0, by simp [Short]⟩
    | cons x l ih =>
      obtain ⟨n,g⟩ := ih
      refine ⟨max (x.1+1) n, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Nat.le_max_left (_+1) n
      exact lt_of_lt_of_le (g _ hy) (le_max_right _ _)
  induction n generalizing l f with
  | zero =>
    cases l with
    | nil => rfl
    | cons x _ => exact (Nat.not_lt_zero _ (k x List.mem_cons_self)).elim
  | succ n ih =>
    obtain ⟨v,u⟩ := zero_step h b
    rw [eval_split,v,ih u (lt_of_le_of_lt (rest_bound l) b) _ k.rest]
    simp

#print axioms zero_digits
end Erdos1020.Stamp
