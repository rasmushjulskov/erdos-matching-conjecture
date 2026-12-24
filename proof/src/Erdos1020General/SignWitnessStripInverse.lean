import Erdos1020General.SignWitnessStripCoeff

/-! The frozen reciprocal, including its untrusted Newton iterations.
Each product is compared with a stored word. The residual is stored as
one more word, so that its norm is a digit sum. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Strip
open Rect
open Erdos1020.Dyad Finset Replay

/-- Sum of absolute coefficients in short lanes. -/
def absOf (w : ℕ) : ℕ := Nat.mod (spanOf valueTop (coords w) (above 224 valueTop (coords w))) (2^224-1)

variable {w a : ℕ}

theorem digits_lt (h : Fits w) : ∀ k < 11, (coord (coords w) k).natAbs < 2^216 :=
  fun k hk => (h.digits k hk).trans_lt h.norm

theorem absOf_eq (h : Fits w) : absOf w = ∑ k ∈ range 11, (coord (coords w) k).natAbs := by
  have s := span_lanes (w := 223) (n := 11) (coords_lt h)
  have p := above_lanes (w := 223) (n := 11) (coords_lt h)
  rw [show 223+1 = 224 from rfl,← valueTop_eq] at s p
  rw [← p] at s
  change spanOf _ _ _ % _ = _
  rw [s]
  refine lanes_sum ?_
  have q : ∑ k ∈ range 11, (coord (coords w) k).natAbs ≤ ∑ _k ∈ range 11, 2^216 :=
    sum_le_sum fun k hk => (digits_lt h k (mem_range.mp hk)).le
  refine lt_of_le_of_lt q ?_
  rw [sum_const,card_range,smul_eq_mul]
  decide +kernel

def slotDigit (w i : ℕ) : ℤ := if sel 10 i then coord (coords w) (rank 10 i) else 0

theorem slot_small (h : Fits w) (i : ℕ) : (slotDigit w i).natAbs < half := by
  rw [slotDigit]
  split
  · rename_i s
    have g : i < 1*10+1 := by
      by_contra q; rw [past_six (by omega)] at s; exact absurd s (by simp)
    refine (digits_lt h _ (valueShape.outside i g s).1).trans ?_
    rw [half_pow]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · rw [half_pow]; exact Nat.two_pow_pos _

theorem ball_wide (h : Fits w) : (ballAt w).data.z = wide (slotDigit w) 11 := by
  rw [ball_z h,unfold6]
  change wide (slotDigit w) 21 = _
  rw [wide,wide,show 21 = 11+10 from rfl,sum_range_add]
  refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
  rw [slotDigit,past_six (by omega)]
  simp

theorem slot_sum (F : ℤ → ℕ) (zero : F 0 = 0) :
    ∑ i ∈ range 11, F (slotDigit w i) = ∑ k ∈ range 11, F (coord (coords w) k) := by
  have a := valueShape.sum 11 (by omega) (fun i => past_six) (fun k _ => F (coord (coords w) k))
  rw [a]
  refine sum_congr rfl fun i _ => ?_
  rw [slotDigit]
  split
  · rfl
  · exact zero

theorem read_word (h : Fits w) (b : ℕ) :
    Packed.read 1 10 ⟨(ballAt w).data.z,b⟩ = canon (slotDigit w) 0 11 := by
  rw [Packed.read,ball_wide h]
  exact chunks_eq (fun i _ => slot_small h i) 8

theorem size_word (h : Fits w) : size (canon (slotDigit w) 0 11) = absOf w := by
  rw [size_canon,absOf_eq h]
  exact slot_sum Int.natAbs rfl

theorem code_canon (d : ℕ → ℤ) (n : ℕ) : code (canon d 0 n) = wide d n := by
  simp only [wide,← list_sum,canon,zero_add]
  induction List.range n with
  | nil => rfl
  | cons a l ih => by_cases h : d a = 0 <;> simp [h,code_cons,ih]

theorem centre_canon (d : ℕ → ℤ) (n : ℕ) : centre (canon d 0 (n+1)) = d 0 := by
  rw [canon_succ]
  have t (d : ℕ → ℤ) (j n : ℕ) : centre (canon d (j+1) n) = 0 := by
    rw [canon]
    induction List.range n with
    | nil => rfl
    | cons a l ih =>
      by_cases h : d a = 0
      · simpa [h] using ih
      · simp only [List.filterMap_cons,ite_eq_right h,centre]
        rw [ih,ite_eq_right (by omega),zero_add]
  by_cases h : d 0 = 0 <;> simp [h,centre,t]

theorem chosen_word (h : Fits w) :
    Ball.chosen ⟨1,10⟩ (ballAt w).data.z = canon (slotDigit w) 0 11 := by
  simp only [Ball.chosen]
  rw [show 10*1+1 = 11 from rfl,ball_wide h,chunks_eq (fun i _ => slot_small h i) 8,List.filter_eq_self]
  intro x hx
  obtain ⟨i,_,e⟩ := List.mem_filterMap.mp hx
  by_cases z : slotDigit w i = 0
  · rw [ite_eq_left z] at e; exact absurd e (by simp)
  rw [ite_eq_right z,Option.some.injEq] at e
  subst e
  refine decide_eq_true ?_
  change degree 1 (0+i) ≤ 10
  rw [zero_add,degree_sel]
  by_contra q
  exact z (by rw [slotDigit,ite_eq_right q])

theorem candidate_word (h : Fits w) :
    Ball.candidate ⟨1,10⟩ (ballAt w).data.z = ⟨⟨(ballAt w).data.z,absOf w⟩,0,true⟩ := by
  rw [Ball.candidate,chosen_word h,Packed.fromDigits,code_canon,size_word h,← ball_wide h]

/-- The balanced constant coefficient. -/
def firstOf (w : ℕ) : ℤ := coord (coords w) 0

theorem slot_first (w : ℕ) : slotDigit w 0 = firstOf w := rfl

theorem lower_word (h : Fits w) : lowerPart (ballAt w).data.z = firstOf w := by
  rw [lowerPart,ball_wide h,show 11 = 10+1 from rfl,upper_wide (slot_small h 0),wide_succ,
    Int.shiftLeft_eq']
  change _ + (base:ℤ)*_ - _ * (base:ℤ) = _
  rw [slot_first]
  ring

/-! One Newton step: `z = q (2 - a q)`, with errors discarded. -/

def twoLess (y : ℕ) : ℕ := Nat.sub (Nat.add (Nat.add valueBias valueBias) (Nat.mul 2 (2^192))) y

def newton (a qz qb y z : ℕ) : Bool :=
  and (productOK (slots a) (normOf a) 0 qz qb 0 (slots y) (normOf y) (errOf y)) <|
  and (Nat.ble (slots y) (Nat.add (Nat.add valueBias valueBias) (Nat.mul 2 (2^192)))) <|
  productOK qz qb 0 (twoLess (slots y)) (Nat.add (Nat.mul 2 (2^192)) (normOf y)) 0
    (slots z) (normOf z) (errOf z)

theorem two_sub {u b : ℕ} (h : Nat.ble u (Nat.add (Nat.add valueBias valueBias) (Nat.mul 2 (2^192))) = true) :
    (Ball.literal 2).sub (biased valueBias u b 0) =
      biased valueBias (twoLess u) (Nat.add (Nat.mul 2 (2^192)) b) 0 := by
  have le : u ≤ valueBias+valueBias+2*2^192 := Nat.le_of_ble_eq_true h
  have c : ((twoLess u:ℕ):ℤ) = (valueBias+valueBias+2*2^192:ℕ) - u := Nat.cast_sub le
  have l : Ball.literal 2 = ⟨⟨((2*2^192:ℕ):ℤ),2*2^192⟩,0,true⟩ := ball_eq (by decide +kernel)
  rw [l,Ball.sub,biased,biased,Ball.neg,Packed.neg,Ball.add,Packed.add,Ball.mk.injEq,Packed.mk.injEq]
  refine ⟨⟨?_,rfl⟩,rfl,rfl⟩
  dsimp only
  rw [c]
  push_cast
  ring

theorem newton_eq {a qz qb y z n : ℕ} (h : newton a qz qb y z = true) :
    Ball.improve ⟨1,10⟩ ⟨(ballAt a).data,0,true⟩ (n+1) (biased valueBias qz qb 0) =
      Ball.improve ⟨1,10⟩ ⟨(ballAt a).data,0,true⟩ n (biased valueBias (slots z) (normOf z) 0) := by
  simp only [newton,Bool.and_eq_true] at h
  obtain ⟨p,l,q⟩ := h
  have e := product_eq p
  have f := product_eq q
  rw [Ball.improve]
  change Ball.improve _ _ n ⟨(Ball.product _ _ ((Ball.literal 2).sub
    ⟨(Ball.product _ (biased valueBias (slots a) (normOf a) 0) _).data,0,true⟩)).data,0,true⟩ = _
  rw [e]
  change Ball.improve _ _ n ⟨(Ball.product _ _ ((Ball.literal 2).sub
    (biased valueBias (slots y) (normOf y) 0))).data,0,true⟩ = _
  rw [two_sub l,f]
  rfl

/-- The initial reciprocal of the constant coefficient. -/
def firstQuot (a : ℕ) : ℕ := Nat.div (Nat.mul (2^192) (2^192)) (Nat.sub (lane 224 (coords a) 0) (2^223))

/-- Every intermediate word for one reciprocal. `r` is the result, `p`
its product with the denominator, and `s` the residual. -/
structure Steps where
  y1 : ℕ
  z1 : ℕ
  y2 : ℕ
  z2 : ℕ
  y3 : ℕ
  z3 : ℕ
  y4 : ℕ
  z4 : ℕ
  p : ℕ
  s : ℕ

def inverseOK (a r : ℕ) (t : Steps) : Bool :=
  let q := firstQuot a
  and (fitOK a) <| and (fitOK r) <| and (fitOK t.s) <|
  and (Nat.ble (Nat.succ (2^223)) (Nat.mod (coords a) (2^224))) <|
  and (newton a (Nat.add valueBias q) q t.y1 t.z1) <|
  and (newton a (slots t.z1) (normOf t.z1) t.y2 t.z2) <|
  and (newton a (slots t.z2) (normOf t.z2) t.y3 t.z3) <|
  and (newton a (slots t.z3) (normOf t.z3) t.y4 t.z4) <|
  and (Nat.beq (coords t.z4) (coords r)) <|
  and (Nat.beq (absOf r) (normOf r)) <|
  and (productOK (slots a) (normOf a) (errOf a) (slots r) (normOf r) 0
    (slots t.p) (normOf t.p) (errOf t.p)) <|
  and (Nat.beq (Nat.add (slots t.s) (slots t.p)) (Nat.add (Nat.add valueBias valueBias) (2^192))) <|
  and (Nat.ble (Nat.succ (Nat.add (2^192) (normOf t.p))) (2^447)) <|
  let low := Nat.sub (Nat.mul 2 (Nat.sub (Nat.mod (coords a) (2^224)) (2^223)))
    (Nat.add (absOf a) (errOf a))
  and (Nat.ble 1 low) <|
  Nat.beq (errOf r) (Nat.div (Nat.sub (Nat.add
    (Nat.mul (Nat.add (absOf t.s) (errOf t.p)) (2^192)) low) 1) low)

theorem inverse_eq {r : ℕ} {t : Steps} (h : inverseOK a r t = true) :
    Ball.inverse ⟨1,10⟩ (ballAt a) = ballAt r ∧ Fits r := by
  simp only [inverseOK,Bool.and_eq_true] at h
  obtain ⟨fa,fr,fs,pos,n1,n2,n3,n4,same,abs,prod,defect,room,low,err⟩ := h
  have fa := fits_of fa
  have fr := fits_of fr
  have fs := fits_of fs
  refine ⟨?_,fr⟩
  have l0 : lane 224 (coords a) 0 = coords a % 2^224 := by
    rw [lane,Nat.mul_zero,pow_zero,Nat.div_one]
  have big : 2^223 < lane 224 (coords a) 0 := by rw [l0]; exact Nat.le_of_ble_eq_true pos
  have fst : firstOf a = ((lane 224 (coords a) 0 - 2^223:ℕ):ℤ) := by
    rw [firstOf,coord,Nat.cast_sub big.le]
  have z4 : slots t.z4 = slots r := by rw [slots,slots,Nat.eq_of_beq_eq_true same]
  have start : (⟨Packed.scalar (((unit*unit:ℕ):ℤ) / lowerPart (ballAt a).data.z),0,true⟩ : Ball) =
      biased valueBias (Nat.add valueBias (firstQuot a)) (firstQuot a) 0 := by
    have e : ((unit*unit:ℕ):ℤ) / lowerPart (ballAt a).data.z = (firstQuot a:ℕ) := by
      rw [lower_word fa,fst,unit_two]
      exact (Int.natCast_div _ _).symm
    rw [e,biased,Packed.scalar,Int.natAbs_natCast]
    rw [Ball.mk.injEq,Packed.mk.injEq]
    refine ⟨⟨?_,rfl⟩,rfl,rfl⟩
    rw [show Nat.add valueBias (firstQuot a) = valueBias+firstQuot a from rfl,Nat.cast_add,
      add_sub_cancel_left]
  have guess : Ball.guess ⟨1,10⟩ (ballAt a) = (ballAt r).data.z := by
    have k : (if (⟨1,10⟩:Grid).order = 0 then 0 else Nat.log2 (⟨1,10⟩:Grid).order + 1) = 3+1 := by
      decide +kernel
    rw [Ball.guess]
    dsimp only
    rw [show (if 10 = 0 then 0 else Nat.log2 10 + 1) = 3+1 from k,start,newton_eq n1,
      show 3 = 2+1 from rfl,newton_eq n2,show 2 = 1+1 from rfl,newton_eq n3,
      show 1 = 0+1 from rfl,newton_eq n4,Ball.improve,z4]
    rfl
  have cand : Ball.candidate ⟨1,10⟩ (ballAt r).data.z = biased valueBias (slots r) (normOf r) 0 := by
    rw [candidate_word fr,Nat.eq_of_beq_eq_true abs]
    rfl
  have pe := product_eq prod
  have def_eq : (Ball.literal 1).sub (biased valueBias (slots t.p) (normOf t.p) (errOf t.p)) =
      ⟨⟨(ballAt t.s).data.z,2^192+normOf t.p⟩,errOf t.p,true⟩ := by
    have l : Ball.literal 1 = ⟨⟨((2^192:ℕ):ℤ),2^192⟩,0,true⟩ := ball_eq (by decide +kernel)
    have q : slots t.s + slots t.p = valueBias+valueBias+2^192 := Nat.eq_of_beq_eq_true defect
    rw [l,Ball.sub,biased,Ball.neg,Packed.neg,Ball.add,Packed.add,Ball.mk.injEq,Packed.mk.injEq]
    refine ⟨⟨?_,rfl⟩,Nat.zero_add _,rfl⟩
    change _ = ((slots t.s:ℕ):ℤ) - valueBias
    have q' := congrArg (Nat.cast : ℕ → ℤ) q
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add] at q'
    dsimp only
    generalize ((2^192:ℕ):ℤ) = u at q' ⊢
    linarith
  have ra := read_word fa (normOf a)
  have rs := read_word fs (2^192+normOf t.p)
  have la : Ball.lower ⟨1,10⟩ (ballAt a) =
      Nat.sub (Nat.mul 2 (Nat.sub (Nat.mod (coords a) (2^224)) (2^223)))
        (Nat.add (absOf a) (errOf a)) := by
    rw [Ball.lower]
    change 2*(centre (Packed.read 1 10 ⟨(ballAt a).data.z,normOf a⟩)).natAbs -
      (size (Packed.read 1 10 ⟨(ballAt a).data.z,normOf a⟩) + errOf a) = _
    rw [ra,size_word fa,show 11 = 10+1 from rfl,centre_canon,slot_first,fst,Int.natAbs_natCast,l0]
    rfl
  rw [Ball.inverse,guess,Ball.acceptInverse]
  rw [cand]
  change (if _ then (⟨(biased valueBias (slots r) (normOf r) 0).data,
    ceiling (Ball.norm ⟨1,10⟩ ((Ball.literal 1).sub (Ball.product ⟨1,10⟩
      (biased valueBias (slots a) (normOf a) (errOf a)) _)) * unit)
      (Ball.lower ⟨1,10⟩ (ballAt a)),true⟩ : Ball) else Ball.reject) = _
  rw [la]
  have nd : Ball.norm ⟨1,10⟩ ((Ball.literal 1).sub (Ball.product ⟨1,10⟩
      (biased valueBias (slots a) (normOf a) (errOf a))
      (biased valueBias (slots r) (normOf r) 0))) = absOf t.s + errOf t.p := by
    rw [pe,def_eq,Ball.norm]
    change size (Packed.read 1 10 ⟨(ballAt t.s).data.z,2^192+normOf t.p⟩) + errOf t.p = _
    rw [rs,size_word fs]
  rw [nd,ite_eq_left]
  · rw [ballAt,biased,biased,Ball.mk.injEq]
    refine ⟨rfl,?_,rfl⟩
    rw [unit_two]
    exact (Nat.eq_of_beq_eq_true err).symm
  · change ((ballAt a).ok && (ballAt a).data.safe && ((Ball.literal 1).sub (Ball.product ⟨1,10⟩
      (biased valueBias (slots a) (normOf a) (errOf a))
      (biased valueBias (slots r) (normOf r) 0))).ok && ((Ball.literal 1).sub (Ball.product ⟨1,10⟩
      (biased valueBias (slots a) (normOf a) (errOf a))
      (biased valueBias (slots r) (normOf r) 0))).data.safe && _) = true
    rw [pe,def_eq]
    have s1 : (ballAt a).data.safe = true := by
      refine decide_eq_true ?_
      rw [half_pow]
      exact fa.norm.trans (Nat.pow_lt_pow_right (by omega) (by omega))
    have s2 : Packed.safe ⟨(ballAt t.s).data.z,2^192+normOf t.p⟩ = true := by
      refine decide_eq_true ?_
      rw [half_pow]
      exact Nat.le_of_ble_eq_true room
    rw [s1]
    simp only [s2,Bool.and_true]
    refine Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true ?_⟩
    exact Nat.le_of_ble_eq_true low

end Erdos1020.Slice.SignWitness.Strip
end
