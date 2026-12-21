import Erdos1020General.DyadDigits

/-! Split the signed digit stream at any positive index. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

def below (k : ℕ) : Digits → Digits
  | [] => []
  | (i,x)::l => if i < k then (i,x)::below k l else below k l

def above (k : ℕ) : Digits → Digits
  | [] => []
  | (i,x)::l => if i < k then above k l else (i-k,x)::above k l

variable {l : Digits}

theorem size_split (k : ℕ) (l : Digits) :
    size (below k l) + size (above k l) = size l := by
  induction l with
  | nil => simp [below,above,size]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    rw [size,below,above]
    split <;> rw [size] <;> omega

theorem short_below (k : ℕ) (l : Digits) : Short k (below k l) := by
  induction l with
  | nil => simp [below,Short]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    rw [below]; split
    · rename_i h
      intro q hq; rcases List.mem_cons.mp hq with rfl|e
      · exact h
      exact ih q e
    exact ih

theorem short_above (k : ℕ) (h : Short n l) : Short (n-k) (above k l) := by
  induction l with
  | nil => simp [above,Short]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    have e : i < n := h _ List.mem_cons_self
    have r := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [above]; split
    · exact r
    intro q hq; rcases List.mem_cons.mp hq with rfl|g
    · dsimp; omega
    exact r _ g

theorem code_cut (k : ℕ) (l : Digits) :
    code l = code (below k l) + (base:ℤ)^k * code (above k l) := by
  induction l with
  | nil => simp [below,above,code]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    rw [code_cons,below,above,ih]
    split
    · rw [code_cons]; ring
    rename_i h
    rw [code_cons,mul_add,← mul_assoc, mul_comm ((base:ℤ)^k) x,mul_assoc x,
      ← pow_add,Nat.add_sub_of_le (le_of_not_gt h)]
    ring

theorem code_radius (h : Short k l) :
    |code l| ≤ (size l:ℤ) * (base:ℤ)^(k-1) := by
  induction l with
  | nil => simp [size,code]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    have e : i < k := h _ List.mem_cons_self
    rw [code_cons,size,Nat.cast_add,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun q hq =>
      h q (List.mem_cons_of_mem _ hq))))
    rw [abs_mul,abs_pow,abs_of_pos base_pos,Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact base_pos : 1 ≤ (base:ℤ))
      (show i ≤ k-1 by omega)) (abs_nonneg _)

theorem high_code (h : size l < half) (p : 0 < k) :
    highPart (code l) k = code (above k l) := by
  let a := (half:ℤ)*(base:ℤ)^(k-1)
  have w : |code (below k l)| < a := by
    refine (code_radius (short_below k l)).trans_lt (mul_lt_mul_of_pos_right ?_
      (pow_pos base_pos _))
    exact_mod_cast (show size (below k l) < half by have := size_split k l; omega)
  have v : (base:ℤ)^k = a+a := by
    unfold a
    rw [← add_mul,← Nat.cast_add,← base_eq,← pow_succ',Nat.sub_add_cancel p]
  have x : 0 ≤ code (below k l)+a := by have := abs_lt.mp w; omega
  have y : code (below k l)+a < (base:ℤ)^k := by rw [v]; have := abs_lt.mp w; omega
  rw [highPart,Int.shiftRight_eq_div_pow,Int.shiftLeft_eq',
    show ((2^(bits*k):ℕ):ℤ)=(base:ℤ)^k by rw [pow_mul,Nat.cast_pow]; rfl,
    show (half:ℤ) * ((2^(bits*(k-1)):ℕ):ℤ) = a by
      unfold a; rw [pow_mul,Nat.cast_pow]; rfl,
    code_cut k l,add_right_comm,Int.add_mul_ediv_left _ _ (pow_pos base_pos k).ne',
    Int.ediv_eq_zero_of_lt x y,zero_add]

theorem low_code (h : size l < half) (p : 0 < k) :
    code l - (highPart (code l) k <<< (bits*k)) = code (below k l) := by
  rw [high_code h p,Int.shiftLeft_eq',code_cut k l,
    show ((2^(bits*k):ℕ):ℤ)=(base:ℤ)^k by rw [pow_mul,Nat.cast_pow]; rfl]
  ring

#print axioms size_split
#print axioms short_below
#print axioms short_above
#print axioms code_cut
#print axioms code_radius
#print axioms high_code
#print axioms low_code
end Erdos1020.Dyad
