import Erdos1020General.DyadCore
import Erdos1020General.SymbolWeights

/-! Extract exact signed digits when the absolute coefficient bound fits the radix. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

noncomputable def eval (f : ℕ → ℝ) : Digits → ℝ
  | [] => 0
  | (i,x)::l => (x:ℝ) * f i + eval f l

def Short (n : ℕ) (l : Digits) := ∀ p ∈ l, p.1 < n

theorem base_eq : base = half+half := by decide +kernel

theorem base_pos : 0 < (base : ℤ) := by decide +kernel

theorem unit_pos : 0 < (unit : ℝ) := by unfold unit; positivity

theorem code_cons (i : ℕ) (x : ℤ) (l : Digits) :
    code ((i,x)::l) = x * (base:ℤ)^i + code l := by
  rw [code,Int.shiftLeft_eq,pow_mul,base,Nat.cast_pow,Nat.cast_ofNat]

theorem code_split (l : Digits) :
    code l = centre l + base * code (rest l) := by
  induction l with
  | nil => simp [code,rest,centre]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    cases i with
    | zero => simp [code_cons,rest,centre,ih,add_assoc]
    | succ i =>
      simp only [code_cons,centre,rest,ih,pow_succ,if_neg (Nat.succ_ne_zero _)]
      ring

theorem centre_bound (l : Digits) : (centre l).natAbs ≤ size l := by
  induction l with
  | nil => simp [centre,size]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    rw [size,centre]
    split <;> omega

theorem rest_bound (l : Digits) : size (rest l) ≤ size l := by
  induction l with
  | nil => simp [rest,size]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    cases i <;> simp only [rest,size] <;> omega

theorem eval_split (f : ℕ → ℝ) (l : Digits) :
    eval f l = (centre l:ℝ) * f 0 + eval (fun i => f (i+1)) (rest l) := by
  induction l with
  | nil => simp [eval,centre,rest]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    cases i <;> simp [eval,centre,rest,ih] <;> ring

theorem Short.rest {l : Digits} (h : Short (n+1) l) : Short n (Dyad.rest l) := by
  induction l with
  | nil => simp [Short,Dyad.rest]
  | cons p l ih =>
    rcases p with ⟨i,x⟩
    have e := h _ List.mem_cons_self
    have g := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    cases i with
    | zero => exact g
    | succ i =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl|u
      · exact Nat.lt_of_succ_lt_succ e
      exact g _ u

theorem upper_code {l : Digits} (h : size l < half) :
    upperPart (code l) = code (rest l) := by
  have b := centre_bound l
  have z : 0 ≤ centre l + (half:ℤ) := by omega
  have w : centre l + (half:ℤ) < (base:ℤ) := by rw [base_eq]; omega
  rw [upperPart,Int.shiftRight_eq_div_pow,show ((2^bits:ℕ):ℤ) = base by rfl,
    code_split,add_right_comm,Int.add_mul_ediv_left _ _ (ne_of_gt base_pos),
    Int.ediv_eq_zero_of_lt z w,zero_add]

theorem lower_code {l : Digits} (h : size l < half) :
    lowerPart (code l) = centre l := by
  rw [lowerPart,upper_code h,Int.shiftLeft_eq',code_split,base]
  ring

theorem eval_digits_step (f : ℕ → ℝ) (z : ℤ) (i n : ℕ) :
    eval f (digits z i (n+1)) =
      (lowerPart z:ℝ) * f i + eval f (digits (upperPart z) (i+1) n) := by
  by_cases hz : z=0
  · subst z
    have a : upperPart 0 = 0 := by decide +kernel
    have b : lowerPart 0 = 0 := by decide +kernel
    cases n <;> simp [digits,a,b,eval]
  rw [digits,if_neg hz]
  change eval f (if lowerPart z = 0 then _ else _) = _
  split
  · rename_i e; rw [e]; simp
  rfl

theorem unpack {l : Digits} (h : size l < half) (b : Short n l)
    (i : ℕ) (f : ℕ → ℝ) :
    eval f (digits (code l) i n) = eval (fun j => f (i+j)) l := by
  induction n generalizing l i with
  | zero =>
    have e : l = [] := by
      cases l with
      | nil => rfl
      | cons x l => exact False.elim (Nat.not_lt_zero _ (b x List.mem_cons_self))
    simp [e,digits,eval]
  | succ n ih =>
    rw [eval_digits_step,lower_code h,upper_code h,ih (lt_of_le_of_lt (rest_bound l) h) b.rest,
      eval_split (fun j => f (i+j)) l]
    simp only [Nat.add_zero,Nat.add_assoc,Nat.add_comm 1]


#print axioms code_split
#print axioms centre_bound
#print axioms upper_code
#print axioms lower_code
#print axioms unpack
end Erdos1020.Dyad
