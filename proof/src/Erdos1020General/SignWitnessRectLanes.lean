import Erdos1020General.SignWitnessRectDigits

/-! Parallel lanes inside one natural number. A lane number is a base
`2^w` number with independently bounded digits. Masks act digit by
digit. The absolute values and their sum use only `Nat` primitives with
direct kernel support. -/

namespace Erdos1020.Slice.SignWitness.Rect
open Finset

def lanes (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, f i * 2^(w*i)

def lane (w U i : ℕ) : ℕ := U / 2^(w*i) % 2^w

variable {w n m i U : ℕ} {f g : ℕ → ℕ}

theorem lanes_succ (w : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    lanes w f (n+1) = lanes w f n + f n * 2^(w*n) := sum_range_succ _ _

theorem lanes_congr (h : ∀ i < n, f i = g i) : lanes w f n = lanes w g n :=
  sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

theorem lanes_add (w : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    lanes w f n + lanes w g n = lanes w (fun i => f i + g i) n := by
  simp only [lanes,← sum_add_distrib,add_mul]

theorem lanes_mul (w c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    c * lanes w f n = lanes w (fun i => c * f i) n := by
  simp only [lanes,mul_sum,mul_assoc]

theorem lanes_lt (h : ∀ i < n, f i < 2^w) : lanes w f n < 2^(w*n) := by
  induction n with
  | zero => simp [lanes]
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h n (by omega)
    have c : (f n + 1) * 2^(w*n) ≤ 2^w * 2^(w*n) := Nat.mul_le_mul_right _ b
    rw [lanes_succ,Nat.mul_succ,pow_add,mul_comm (2^(w*n))]
    rw [Nat.succ_mul] at c
    omega

theorem lanes_split (w : ℕ) (f : ℕ → ℕ) (m n : ℕ) :
    lanes w f (m+n) = lanes w f m + 2^(w*m) * lanes w (fun i => f (m+i)) n := by
  rw [lanes,sum_range_add,lanes,lanes,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_add,pow_add]
  ring

theorem lane_lanes (h : ∀ i < n, f i < 2^w) (hi : i < n) : lane w (lanes w f n) i = f i := by
  obtain ⟨k,rfl⟩ : ∃ k, n = i+(k+1) := ⟨n-i-1,by omega⟩
  have a := lanes_lt (n := i) (w := w) (f := f) fun j hj => h j (by omega)
  have b : lanes w (fun j => f (i+j)) (k+1) = f i + 2^w * lanes w (fun j => f (i+(1+j))) k := by
    rw [add_comm k,lanes_split]
    simp [lanes]
  rw [lane,lanes_split,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt a,
    zero_add,b,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i (by omega))]

theorem lane_lt (w U i : ℕ) : lane w U i < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem lanes_lane (h : U < 2^(w*n)) : lanes w (lane w U) n = U := by
  induction n generalizing U with
  | zero => simp only [mul_zero,pow_zero] at h; simp [lanes]; omega
  | succ n ih =>
    have e : U % 2^(w*n) < 2^(w*n) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have v : lanes w (lane w U) n = lanes w (lane w (U % 2^(w*n))) n := by
      apply lanes_congr
      intro i hi
      have s : 2^(w*n) = 2^(w*i) * 2^(w*(n-i)) := by
        rw [← pow_add,← mul_add]; congr 2; omega
      rw [lane,lane,s,Nat.mod_mul_right_div_self]
      exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by
        calc w = w*1 := (mul_one _).symm
          _ ≤ w*(n-i) := Nat.mul_le_mul_left _ (by omega)))).symm
    have q : U / 2^(w*n) < 2^w := Nat.div_lt_of_lt_mul (by rwa [← pow_add])
    rw [lanes_succ,v,ih e,lane,Nat.mod_eq_of_lt q,mul_comm (U / _)]
    exact Nat.mod_add_div _ _

theorem and_split {a b x y k : ℕ} (ha : a < 2^k) (hb : b < 2^k) :
    (a + x*2^k) &&& (b + y*2^k) = (a &&& b) + (x &&& y)*2^k := by
  have c : a &&& b < 2^k := Nat.and_lt_two_pow _ hb
  apply Nat.eq_of_testBit_eq
  intro i
  rw [add_comm a,add_comm b,add_comm (a &&& b),mul_comm x,mul_comm y,mul_comm (x &&& y),
    Nat.testBit_and,Nat.testBit_two_pow_mul_add _ ha,Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ c]
  split <;> simp only [Nat.testBit_and]

theorem lanes_and (hf : ∀ i < n, f i < 2^w) (hg : ∀ i < n, g i < 2^w) :
    lanes w f n &&& lanes w g n = lanes w (fun i => f i &&& g i) n := by
  induction n with
  | zero => simp [lanes]
  | succ n ih =>
    simp only [lanes_succ]
    rw [and_split (lanes_lt fun i hi => hf i (by omega)) (lanes_lt fun i hi => hg i (by omega)),
      ih (fun i hi => hf i (by omega)) (fun i hi => hg i (by omega))]

theorem lanes_sum (h : ∑ i ∈ range n, f i < 2^w-1) :
    lanes w f n % (2^w-1) = ∑ i ∈ range n, f i := by
  have e : lanes w f n ≡ ∑ i ∈ range n, f i [MOD 2^w-1] := by
    induction n with
    | zero => rfl
    | succ n ih =>
    rw [lanes_succ,sum_range_succ]
    refine (ih (by rw [sum_range_succ] at h; omega)).add ?_
    have a : 2^w ≡ 1 [MOD 2^w-1] := by
      refine (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mpr dvd_rfl |>.symm
    simpa [pow_mul] using (a.pow n).mul_left (f n)
  rw [e,Nat.mod_eq_of_lt h]

/-- Digits at least the bias, with the bias removed. All others are zero. -/
def above (w top U : ℕ) : ℕ :=
  let s := Nat.land U top
  Nat.land U (Nat.sub s (Nat.shiftRight s (w-1)))

/-- Digitwise distance from the bias. -/
def spanOf (top U p : ℕ) : ℕ := Nat.sub (Nat.add (Nat.add p p) top) U

theorem and_top {u : ℕ} (h : u < 2^(w+1)) : u &&& 2^w = if 2^w ≤ u then 2^w else 0 := by
  have p := Nat.two_pow_pos w
  have d : u = u % 2^w + (u/2^w)*2^w := by rw [mul_comm]; exact (Nat.mod_add_div _ _).symm
  have q : u/2^w < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
  have m := Nat.mod_lt u p
  have t := and_split (x := u/2^w) (y := 1) m p
  rw [← d,zero_add,one_mul,Nat.and_zero,zero_add] at t
  rw [t]
  obtain c | c : u/2^w = 0 ∨ u/2^w = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp q)
  · have l : u < 2^w := (Nat.div_eq_zero_iff_lt p).mp c
    rw [c,ite_eq_right (by omega)]; simp
  · have l : 2^w ≤ u := (Nat.one_le_div_iff p).mp c.ge
    rw [c,ite_eq_left l]; simp

theorem above_lanes (h : U < 2^((w+1)*n)) :
    above (w+1) (lanes (w+1) (fun _ => 2^w) n) U =
      lanes (w+1) (fun i => lane (w+1) U i - 2^w) n := by
  have lt := lane_lt (w+1) U
  have s : (2:ℕ)^(w+1) = 2^w+2^w := by rw [pow_succ]; omega
  have pos := Nat.two_pow_pos w
  have a : U &&& lanes (w+1) (fun _ => 2^w) n =
      lanes (w+1) (fun i => if 2^w ≤ lane (w+1) U i then 2^w else 0) n := by
    conv_lhs => rw [← lanes_lane h]
    rw [lanes_and (fun i _ => lt i) (fun i _ => by omega)]
    exact lanes_congr fun i _ => and_top (lt i)
  have b : lanes (w+1) (fun i => if 2^w ≤ lane (w+1) U i then 2^w else 0) n =
      2^w * lanes (w+1) (fun i => if 2^w ≤ lane (w+1) U i then 1 else 0) n := by
    rw [lanes_mul]
    exact lanes_congr fun i _ => by split <;> simp
  have c : lanes (w+1) (fun i => if 2^w ≤ lane (w+1) U i then 2^w else 0) n -
      lanes (w+1) (fun i => if 2^w ≤ lane (w+1) U i then 1 else 0) n =
      lanes (w+1) (fun i => if 2^w ≤ lane (w+1) U i then 2^w-1 else 0) n := by
    rw [Nat.sub_eq_iff_eq_add (by rw [b]; exact Nat.le_mul_of_pos_left _ pos),lanes_add]
    exact lanes_congr fun i _ => by split <;> omega
  change U &&& ((U &&& _) - (U &&& _) >>> (w+1-1)) = _
  rw [a,Nat.add_sub_cancel,Nat.shiftRight_eq_div_pow]
  conv_lhs => rw [b,Nat.mul_div_cancel_left _ pos,← b,c]
  conv_lhs => lhs; rw [← lanes_lane h]
  rw [lanes_and (fun i _ => lt i) (fun i _ => by split <;> omega)]
  apply lanes_congr
  intro i _
  have := lt i
  split
  · rename_i q
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_sub_mod q,Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.and_zero]; omega

theorem span_lanes (h : U < 2^((w+1)*n)) :
    spanOf (lanes (w+1) (fun _ => 2^w) n) U
      (lanes (w+1) (fun i => lane (w+1) U i - 2^w) n) =
      lanes (w+1) (fun i => ((lane (w+1) U i : ℤ) - 2^w).natAbs) n := by
  change (_ + _ + _) - U = _
  conv_lhs => rhs; rw [← lanes_lane h]
  rw [Nat.sub_eq_iff_eq_add]
  · simp only [lanes_add]
    refine lanes_congr fun i _ => ?_
    have : ((2^w:ℕ):ℤ) = 2^w := by push_cast; rfl
    omega
  · simp only [lanes_add]
    refine sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
    dsimp only
    omega

theorem and_mask {u a k : ℕ} (h : u < 2^(k+a)) :
    u &&& (2^(k+a) - 2^k) = u - u % 2^k := by
  have e : 2^(k+a) - 2^k = 0 + (2^a-1)*2^k := by
    rw [Nat.sub_mul,one_mul,zero_add,pow_add,mul_comm]
  have v : u = u % 2^k + (u/2^k)*2^k := by rw [mul_comm]; exact (Nat.mod_add_div _ _).symm
  conv_lhs => rw [e,v,and_split (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)]
  rw [Nat.and_zero,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rwa [← pow_add]))]
  omega

end Erdos1020.Slice.SignWitness.Rect
