import Erdos1020General.DyadSplit

/-! The divide-and-conquer decoder preserves every evaluation of a valid digit stream. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

theorem eval_append (f : ℕ → ℝ) (l r : Digits) :
    eval f (l++r) = eval f l + eval f r := by
  induction l with
  | nil => simp [eval]
  | cons a l ih => rcases a with ⟨i,z⟩; simp [eval,ih,add_assoc]

variable {l : Digits}

theorem eval_cut (f : ℕ → ℝ) (i k : ℕ) (l : Digits) :
    eval (fun j => f (i+j)) l =
      eval (fun j => f (i+j)) (below k l) +
      eval (fun j => f (i+k+j)) (above k l) := by
  induction l with
  | nil => simp [eval,above,below]
  | cons p l ih =>
    rcases p with ⟨j,x⟩
    rw [eval,below,above,ih]
    split
    · rw [eval,add_assoc]
    rename_i h
    rw [eval,show i+k+(j-k) = i+j by omega,add_left_comm]

theorem eval_small (f : ℕ → ℝ) (i : ℕ) (h : Short n l) (q : n ≤ 1) :
    eval (fun j => f (i+j)) l = (code l:ℝ) * f i := by
  induction l with
  | nil => simp [eval,code]
  | cons p l ih =>
    rcases p with ⟨j,x⟩
    have e : j < n := h _ List.mem_cons_self
    have r := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hj : j = 0 := by omega
    subst j
    rw [eval,r,code_cons,pow_zero,mul_one,Int.cast_add,add_mul,Nat.add_zero]

theorem unpack_chunks (h : size l < half) (b : Short n l) (i k : ℕ) (f : ℕ → ℝ) :
    eval f (chunks (code l) i n k) = eval (fun j => f (i+j)) l := by
  induction k generalizing n l i with
  | zero => exact unpack h b i f
  | succ k ih =>
    rw [chunks]
    split
    · rename_i e; rw [← unpack h b i f,e]; cases n <;> simp [digits]
    split
    · rename_i q; simp [eval_small f i b q,eval]
    rename_i q
    have p : 0 < n/2 := by omega
    have u := size_split (n/2) l
    have a1 : size (below (n/2) l) < half := by omega
    have a2 : size (above (n/2) l) < half := by omega
    dsimp only
    rw [eval_append,low_code h p,high_code h p,ih a1 (short_below _ _),
      ih a2 (short_above _ b),eval_cut f i (n/2) l]

#print axioms eval_append
#print axioms eval_cut
#print axioms eval_small
#print axioms unpack_chunks
end Erdos1020.Dyad
