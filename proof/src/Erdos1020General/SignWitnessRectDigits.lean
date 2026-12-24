import Erdos1020General.DyadPricing

/-! Balanced digits of the frozen Kronecker packing, stated as sums over
the slot index. A slot function `d` determines both the packed integer
and the exact list returned by `Dyad.chunks`. -/

namespace Erdos1020.Slice.SignWitness.Rect
open Erdos1020.Dyad Finset

def wide (d : ℕ → ℤ) (n : ℕ) : ℤ := ∑ i ∈ range n, d i * (base:ℤ)^i

def canon (d : ℕ → ℤ) (j n : ℕ) : Digits :=
  (List.range n).filterMap fun i => if d i = 0 then none else some (j+i,d i)

variable {d : ℕ → ℤ} {j k n m : ℕ} {z : ℤ}

theorem wide_succ (d : ℕ → ℤ) (n : ℕ) :
    wide d (n+1) = d 0 + base * wide (fun i => d (i+1)) n := by
  rw [wide,sum_range_succ',wide,mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem wide_add (d : ℕ → ℤ) (m n : ℕ) :
    wide d (m+n) = wide d m + (base:ℤ)^m * wide (fun i => d (m+i)) n := by
  rw [wide,sum_range_add,wide,wide,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem canon_succ (d : ℕ → ℤ) (j n : ℕ) :
    canon d j (n+1) =
      (if d 0 = 0 then [] else [(j,d 0)]) ++ canon (fun i => d (i+1)) (j+1) n := by
  rw [canon,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map]
  have e : (fun i => if d i = 0 then none else some (j+i,d i)) ∘ Nat.succ =
      fun i => if d (i+1) = 0 then none else some (j+1+i,d (i+1)) := by
    funext i
    simp only [Function.comp_apply,Nat.succ_eq_add_one,add_assoc,add_comm 1]
  rw [e]
  by_cases h : d 0 = 0 <;> simp [h,canon]

theorem canon_add (d : ℕ → ℤ) (j m n : ℕ) :
    canon d j (m+n) = canon d j m ++ canon (fun i => d (m+i)) (j+m) n := by
  rw [canon,List.range_add,List.filterMap_append,List.filterMap_map]
  simp only [canon,Function.comp_def,add_assoc]

theorem wide_small (h : ∀ i < n, (d i).natAbs < half) :
    2 * (wide d n).natAbs < base^n := by
  induction n generalizing d with
  | zero => simp [wide]
  | succ n ih =>
    have a := h 0 (by omega)
    have b := ih (d := fun i => d (i+1)) (fun i hi => h (i+1) (by omega))
    have e := base_eq
    rw [wide_succ]
    have s : (d 0 + (base:ℤ) * wide (fun i => d (i+1)) n).natAbs ≤
        (d 0).natAbs + base * (wide (fun i => d (i+1)) n).natAbs := by
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul,Int.natAbs_natCast]
    have t : base * (2*(wide (fun i => d (i+1)) n).natAbs) + base ≤ base*base^n := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ b
    rw [pow_succ,mul_comm (base^n)]
    have u : base * (2*(wide (fun i => d (i+1)) n).natAbs) =
      2*(base*(wide (fun i => d (i+1)) n).natAbs) := by ring
    omega

theorem canon_zero (h : ∀ i < n, (d i).natAbs < half) (e : wide d n = 0) :
    canon d j n = [] := by
  induction n generalizing d j with
  | zero => rfl
  | succ n ih =>
    rw [wide_succ] at e
    have a := h 0 (by omega)
    have q := base_eq
    have c : wide (fun i => d (i+1)) n = 0 := by
      by_contra c
      have g : 1 ≤ (wide (fun i => d (i+1)) n).natAbs := Int.natAbs_pos.mpr c
      have r : d 0 = -((base:ℤ) * wide (fun i => d (i+1)) n) := by linarith
      rw [r,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] at a
      have := Nat.mul_le_mul_left base g
      omega
    have f : d 0 = 0 := by rw [c] at e; simpa using e
    rw [canon_succ,ih (fun i hi => h (i+1) (by omega)) c,f]
    rfl

theorem upper_wide (h : (d 0).natAbs < half) (n : ℕ) :
    upperPart (wide d (n+1)) = wide (fun i => d (i+1)) n := by
  have q := base_eq
  rw [upperPart,wide_succ,Int.shiftRight_eq_div_pow]
  have e : ((2^bits:ℕ):ℤ) = (base:ℤ) := rfl
  rw [show d 0 + (base:ℤ)*wide (fun i => d (i+1)) n + half =
    (d 0 + half) + (base:ℤ)*wide (fun i => d (i+1)) n by ring,e,
    Int.add_mul_ediv_left _ _ base_pos.ne',
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

theorem digits_eq (h : ∀ i < n, (d i).natAbs < half) :
    digits (wide d n) j n = canon d j n := by
  induction n generalizing d j with
  | zero => rfl
  | succ n ih =>
    by_cases z : wide d (n+1) = 0
    · rw [z,canon_zero h z,digits,ite_eq_left rfl]
    have u := upper_wide (h 0 (by omega)) n
    have l : wide d (n+1) - (wide (fun i => d (i+1)) n <<< bits) = d 0 := by
      rw [wide_succ,Int.shiftLeft_eq']
      change _ - _ * (base:ℤ) = _
      ring
    rw [digits,ite_eq_right z]
    simp only [u,l]
    rw [ih (fun i hi => h (i+1) (by omega)),canon_succ]
    by_cases c : d 0 = 0 <;> simp [c]

theorem high_wide (h : ∀ i < m, (d i).natAbs < half) (hm : 0 < m) (n : ℕ) :
    highPart (wide d (m+n)) m = wide (fun i => d (m+i)) n := by
  obtain ⟨m,rfl⟩ : ∃ k, m = k+1 := ⟨m-1,by omega⟩
  have q := base_eq
  have a := h m (by omega)
  have b := wide_small (d := d) (n := m) (fun i hi => h i (by omega))
  have s : wide d (m+1) = wide d m + d m * (base:ℤ)^m := sum_range_succ _ _
  have g : (0:ℤ) < (base:ℤ)^m := pow_pos base_pos m
  have w : (2*(wide d m).natAbs:ℤ) < (base:ℤ)^m := by exact_mod_cast b
  have lo : 0 ≤ wide d (m+1) + half*(base:ℤ)^m := by
    rw [s]
    nlinarith [abs_le.mp (Int.natCast_natAbs (wide d m)).ge, Int.natCast_natAbs (wide d m),
      neg_abs_le (wide d m),show (0:ℤ) ≤ d m + half - 1 by omega]
  have hi : wide d (m+1) + half*(base:ℤ)^m < (base:ℤ)^(m+1) := by
    rw [s,pow_succ]
    nlinarith [Int.natCast_natAbs (wide d m),le_abs_self (wide d m),
      show (d m:ℤ) + half + 1 ≤ base by omega]
  have p : ((2^(bits*(m+1)):ℕ):ℤ) = (base:ℤ)^(m+1) := by
    rw [pow_mul]; push_cast; rfl
  rw [highPart,wide_add,Int.shiftRight_eq_div_pow,Int.shiftLeft_eq',p]
  rw [show ((2^(bits*(m+1-1)):ℕ):ℤ) = (base:ℤ)^m by
    rw [Nat.add_sub_cancel,pow_mul]; push_cast; rfl]
  rw [show wide d (m+1) + (base:ℤ)^(m+1)*wide (fun i => d (m+1+i)) n + half*(base:ℤ)^m =
    (wide d (m+1) + half*(base:ℤ)^m) + (base:ℤ)^(m+1)*wide (fun i => d (m+1+i)) n by ring,
    Int.add_mul_ediv_left _ _ (pow_pos base_pos _).ne',Int.ediv_eq_zero_of_lt lo hi,zero_add]

/-- Splitting the digit range agrees with the direct recursion. -/
theorem chunks_eq (h : ∀ i < n, (d i).natAbs < half) (k : ℕ) :
    chunks (wide d n) j n k = canon d j n := by
  induction k generalizing d j n with
  | zero => exact digits_eq h
  | succ k ih =>
    by_cases z : wide d n = 0
    · rw [chunks,ite_eq_left z,canon_zero h z]
    rw [chunks,ite_eq_right z]
    by_cases o : n ≤ 1
    · rw [ite_eq_left o]
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · exact absurd rfl z
      have e : wide d 1 = d 0 := by simp [wide]
      rw [e] at z ⊢
      simp [canon,z]
    rw [ite_eq_right o]
    have split : n = n/2 + (n-n/2) := by omega
    have a := high_wide (d := d) (m := n/2) (fun i hi => h i (by omega)) (by omega) (n-n/2)
    rw [← split] at a
    have b : wide d n - (wide (fun i => d (n/2+i)) (n-n/2) <<< (bits*(n/2))) = wide d (n/2) := by
      conv_lhs => rw [split,wide_add,← split]
      rw [Int.shiftLeft_eq',pow_mul,Nat.cast_pow]
      change _ - _ * (base:ℤ)^(n/2) = _
      ring
    dsimp only
    rw [a,b,ih (fun i hi => h i (by omega)),ih (d := fun i => d (n/2+i)) (fun i hi => h _ (by omega)),
      ← canon_add,← split]

theorem list_sum {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

theorem size_canon (d : ℕ → ℤ) (n : ℕ) : size (canon d 0 n) = ∑ i ∈ range n, (d i).natAbs := by
  rw [← list_sum,canon]
  simp only [zero_add]
  induction List.range n with
  | nil => rfl
  | cons a l ih =>
    by_cases h : d a = 0 <;> simp [h,size,ih]

/-- The exact outcome of cutting and rounding, slot by slot. -/
theorem cut_canon (g : Grid) (d : ℕ → ℤ) (n : ℕ) :
    code (cut g (canon d 0 n)).1 =
      wide (fun i => if degree g.step i ≤ g.order then d i >>> precision else 0) n ∧
    size (cut g (canon d 0 n)).1 =
      ∑ i ∈ range n, (if degree g.step i ≤ g.order then (d i >>> precision).natAbs else 0) ∧
    (cut g (canon d 0 n)).2 =
      ∑ i ∈ range n, (if degree g.step i ≤ g.order then
        (d i - ((d i >>> precision) <<< precision)).natAbs else (d i).natAbs) := by
  simp only [wide,← list_sum,canon,zero_add]
  induction List.range n with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a l ih =>
    obtain ⟨u,v,w⟩ := ih
    by_cases h : d a = 0
    · simp [h,u,v,w]
    by_cases q : degree g.step a ≤ g.order
    · simp [h,q,cut,code_cons,size,u,v,w]
    simp [h,q,cut,u,v,w]

end Erdos1020.Slice.SignWitness.Rect
