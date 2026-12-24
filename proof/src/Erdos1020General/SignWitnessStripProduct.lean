import Erdos1020General.SignWitnessStripMasks

/-! One product of two balls, checked with a fixed number of operations
on natural numbers. The first group of lemmas applies to every integer
given by its biased slots. -/

namespace Erdos1020.Slice.SignWitness.Strip
open Rect
open Erdos1020.Dyad Finset

variable {n i u : ℕ}

theorem half_pow : half = 2^447 := by decide +kernel
theorem base_two : base = 2^448 := by decide +kernel
theorem unit_two : unit = 2^192 := by decide +kernel

/-- The balanced digit read from a biased slot number. -/
def signedAt (u i : ℕ) : ℤ := (lane 448 u i:ℤ) - (2^447:ℕ)

theorem lanes_wide (f : ℕ → ℕ) (n : ℕ) : ((lanes 448 f n:ℕ):ℤ) = wide (fun i => f i) n := by
  rw [lanes,wide,Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_mul,pow_mul,base_two]
  push_cast
  rfl

theorem wide_sub (d e : ℕ → ℤ) (n : ℕ) : wide (fun i => d i - e i) n = wide d n - wide e n := by
  simp only [wide,sub_mul,sum_sub_distrib]

theorem signed_wide (h : u < 2^(448*n)) :
    wide (signedAt u) n = (u:ℤ) - (lanes 448 (fun _ => 2^447) n:ℕ) := by
  have a := lanes_wide (lane 448 u) n
  rw [lanes_lane h] at a
  rw [a,lanes_wide,← wide_sub]
  rfl

/-- All absolute digits are far below the radix once the mask is zero. -/
theorem small_digits {a : ℕ → ℕ} (ha : ∀ i < n, a i < 2^448)
    (h : lanes 448 a n &&& lanes 448 (fun _ => 2^448-2^438) n = 0) :
    ∀ i < n, a i < 2^438 := by
  intro i hi
  rw [lanes_and ha (fun i _ => by omega)] at h
  have z := (sum_eq_zero_iff.mp h) i (mem_range.mpr hi)
  have y : a i &&& (2^448-2^438) = 0 := by
    rcases Nat.mul_eq_zero.mp z with y | y
    · exact y
    · exact absurd y (Nat.two_pow_pos _).ne'
  have e := and_mask (u := a i) (k := 438) (a := 10) (ha i hi)
  rw [show 438+10 = 448 from rfl,y] at e
  have := Nat.mod_lt (a i) (Nat.two_pow_pos 438)
  omega

/-- The common decoding of a slot number: its digits and their span. -/
structure Decoded (n u : ℕ) (p a : ℕ) : Prop where
  bound : u < 2^(448*n)
  pos : p = lanes 448 (fun i => lane 448 u i - 2^447) n
  span : a = lanes 448 (fun i => (signedAt u i).natAbs) n
  small : ∀ i < n, (signedAt u i).natAbs < 2^438

theorem decoded {top high : ℕ} (ht : top = lanes 448 (fun _ => 2^447) n)
    (hh : high = lanes 448 (fun _ => 2^448-2^438) n)
    (size : Nat.beq (Nat.shiftRight u (448*n)) 0 = true)
    (ok : Nat.beq (Nat.land (spanOf top u (above 448 top u)) high) 0 = true) :
    Decoded n u (above 448 top u) (spanOf top u (above 448 top u)) := by
  have b : u < 2^(448*n) := by
    have e : u >>> (448*n) = 0 := Nat.eq_of_beq_eq_true size
    rw [Nat.shiftRight_eq_div_pow] at e
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp e
  have p := above_lanes (w := 447) (n := n) (U := u) b
  have s := span_lanes (w := 447) (n := n) (U := u) b
  rw [show 447+1 = 448 from rfl,← ht] at p s
  rw [← p] at s
  have c (i : ℕ) : ((lane 448 u i:ℤ) - 2^447).natAbs = (signedAt u i).natAbs := by
    rw [signedAt]; push_cast; rfl
  simp only [c] at s
  refine ⟨b,p,s,?_⟩
  have z : spanOf top u (above 448 top u) &&& high = 0 := Nat.eq_of_beq_eq_true ok
  rw [s,hh] at z
  refine small_digits (fun i _ => ?_) z
  have := lane_lt 448 u i
  rw [signedAt]
  omega

theorem Decoded.half {p a : ℕ} (h : Decoded n u p a) : ∀ i < n, (signedAt u i).natAbs < half := by
  intro i hi
  have := h.small i hi
  rw [half_pow]
  omega

theorem sum_small {f : ℕ → ℕ} (hn : n ≤ 512) (h : ∀ i < n, f i < 2^438) :
    ∑ i ∈ range n, f i < 2^448-1 := by
  have a : ∑ i ∈ range n, f i ≤ ∑ _i ∈ range n, (2^438-1) :=
    sum_le_sum fun i hi => by have := h i (mem_range.mp hi); omega
  rw [sum_const,card_range,smul_eq_mul] at a
  have b := Nat.mul_le_mul_right (2^438-1) hn
  omega

theorem sum_keep {f : ℕ → ℕ} {b : ℕ → Bool} (hn : n ≤ 512) (h : ∀ i < n, f i < 2^438) :
    (lanes 448 f n &&& lanes 448 (fun i => if b i then 2^448-1 else 0) n) % (2^448-1) =
      ∑ i ∈ range n, if b i then f i else 0 := by
  rw [lanes_and (fun i hi => (h i hi).trans (by omega)) (fun i _ => by split <;> omega)]
  have e : lanes 448 (fun i => f i &&& if b i then 2^448-1 else 0) n =
      lanes 448 (fun i => if b i then f i else 0) n := by
    refine lanes_congr fun i hi => ?_
    split
    · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ((h i hi).trans (by omega))]
    · exact Nat.and_zero _
  rw [e,lanes_sum (sum_small hn fun i hi => by
    have := h i hi
    split <;> omega)]

theorem sum_all {f : ℕ → ℕ} (hn : n ≤ 512) (h : ∀ i < n, f i < 2^438) :
    lanes 448 f n % (2^448-1) = ∑ i ∈ range n, f i := lanes_sum (sum_small hn h)

theorem sum_low {f : ℕ → ℕ} {b : ℕ → Bool} (hn : n ≤ 512) (h : ∀ i < n, f i < 2^448) :
    (lanes 448 f n &&& lanes 448 (fun i => if b i then 2^192-1 else 0) n) % (2^448-1) =
      ∑ i ∈ range n, if b i then f i % 2^192 else 0 := by
  rw [lanes_and h (fun i _ => by split <;> omega)]
  have e : lanes 448 (fun i => f i &&& if b i then 2^192-1 else 0) n =
      lanes 448 (fun i => if b i then f i % 2^192 else 0) n := by
    refine lanes_congr fun i _ => ?_
    split
    · rw [Nat.and_two_pow_sub_one_eq_mod]
    · exact Nat.and_zero _
  rw [e,lanes_sum (sum_small hn fun i _ => by
    have := Nat.mod_lt (f i) (Nat.two_pow_pos 192)
    split <;> omega)]

theorem floor_low (x : ℕ) :
    ((x:ℤ) - (2^447:ℕ)) >>> 192 = ((x/2^192:ℕ):ℤ) - (2^255:ℕ) := by
  rw [Int.shiftRight_eq_div_pow]
  have := Nat.mod_add_div x (2^192)
  omega

theorem rest_low (x : ℕ) :
    (((x:ℤ) - (2^447:ℕ)) - ((((x:ℤ) - (2^447:ℕ)) >>> 192) <<< 192)).natAbs = x % 2^192 := by
  rw [floor_low,Int.shiftLeft_eq']
  have := Nat.mod_add_div x (2^192)
  omega

/-- The absolute rounded digit, from the absolute digit and the remainder. -/
theorem abs_floor (x : ℕ) :
    2^192 * (((x:ℤ) - (2^447:ℕ)) >>> 192).natAbs + 2*((x-2^447) % 2^192) =
      ((x:ℤ) - (2^447:ℕ)).natAbs + x % 2^192 := by
  rw [floor_low]
  omega

theorem degree_sel (i : ℕ) : degree 1 i ≤ 10 ↔ sel 10 i = true :=
  ⟨Nat.ble_eq_true_of_le,Nat.le_of_ble_eq_true⟩

/-- Rounded digits at the kept slots of a biased product. -/
theorem keep_high {n u v : ℕ} (b : u < 2^(448*n)) {c : ℕ → Bool}
    (h : (u &&& lanes 448 (fun i => if c i then 2^448-2^192 else 0) n) +
        lanes 448 (fun i => if c i then 2^223 else 0) n * 2^192 =
      v * 2^192 + lanes 448 (fun i => if c i then 2^447 else 0) n) :
    wide (fun i => if c i then signedAt u i >>> 192 else 0) n =
      (v:ℤ) - (lanes 448 (fun i => if c i then 2^223 else 0) n:ℕ) := by
  have lt := lane_lt 448 u
  have a : u &&& lanes 448 (fun i => if c i then 2^448-2^192 else 0) n =
      2^192 * lanes 448 (fun i => if c i then lane 448 u i/2^192 else 0) n := by
    conv_lhs => lhs; rw [← lanes_lane b]
    rw [lanes_and (fun i _ => lt i) (fun i _ => by split <;> omega),lanes_mul]
    refine lanes_congr fun i _ => ?_
    split
    · have e := and_mask (u := lane 448 u i) (k := 192) (a := 256) (lt i)
      rw [show 192+256 = 448 from rfl] at e
      rw [e]
      have := Nat.mod_add_div (lane 448 u i) (2^192)
      omega
    · rw [Nat.and_zero,mul_zero]
  have t : lanes 448 (fun i => if c i then 2^447 else 0) n =
      2^192 * lanes 448 (fun i => if c i then 2^255 else 0) n := by
    rw [lanes_mul]
    exact lanes_congr fun i _ => by split <;> rfl
  rw [a,t] at h
  have r : lanes 448 (fun i => if c i then lane 448 u i/2^192 else 0) n +
      lanes 448 (fun i => if c i then 2^223 else 0) n =
      v + lanes 448 (fun i => if c i then 2^255 else 0) n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 192)
    rw [mul_add,mul_add,mul_comm _ (lanes 448 (fun i => if c i then 2^223 else 0) n),
      mul_comm _ v]
    exact h
  have s : wide (fun i => if c i then signedAt u i >>> 192 else 0) n =
      (lanes 448 (fun i => if c i then lane 448 u i/2^192 else 0) n:ℕ) -
      (lanes 448 (fun i => if c i then 2^255 else 0) n:ℕ) := by
    rw [lanes_wide,lanes_wide,← wide_sub]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    congr 1
    split
    · rw [signedAt,floor_low]
    · rfl
  rw [s]
  omega

/-- A ball whose slots are given by a biased natural number. -/
def biased (k e b r : ℕ) : Ball := ⟨⟨(e:ℤ)-(k:ℤ),b⟩,r,true⟩

def lossOf (ab ar bb br : ℕ) := Nat.add (Nat.mul ar (Nat.add bb br)) (Nat.mul ab br)

/-- The second stage uses only the product slots and small numbers. -/
def roundOK (u e b r loss : ℕ) : Bool :=
  let p := above 448 top u
  let a := spanOf top u p
  let all := Nat.mod a (2^448-1)
  let main := Nat.mod (Nat.land a keep) (2^448-1)
  let low := Nat.mod (Nat.land u keepLow) (2^448-1)
  and (Nat.beq (Nat.shiftRight u 9408) 0) <|
  and (Nat.beq (Nat.land a high) 0) <|
  and (Nat.beq (Nat.add (Nat.land u keepHigh) raisedBias)
    (Nat.add (Nat.shiftLeft e 192) topKeep)) <|
  and (Nat.beq (Nat.add (Nat.shiftLeft b 192)
      (Nat.mul 2 (Nat.mod (Nat.land p keepLow) (2^448-1)))) (Nat.add main low)) <|
  Nat.beq (Nat.div (Nat.add (Nat.add loss (Nat.add low (Nat.sub all main))) (2^192-1)) (2^192)) r

def productOK (ae ab ar be bb br e b r : ℕ) : Bool :=
  and (Nat.ble (Nat.succ (Nat.mul ab bb)) (2^447)) <|
  roundOK (Nat.sub (Nat.add (Nat.mul ae be) productBias) (Nat.mul valueBias (Nat.add ae be)))
    e b r (lossOf ab ar bb br)

theorem round_eq {u e b r loss : ℕ} {z : ℤ} (hz : z = (u:ℤ) - (top:ℤ))
    (h : roundOK u e b r loss = true) :
    let t := cut ⟨1,10⟩ (chunks z 0 21 8)
    Packed.fromDigits t.1 = ⟨(e:ℤ)-(valueBias:ℤ),b⟩ ∧ ceiling (loss+t.2) unit = r := by
  simp only [roundOK,Bool.and_eq_true] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have D := decoded top_eq high_eq h1 h2
  have lt := lane_lt 448 u
  have w : wide (signedAt u) 21 = z := by rw [signed_wide D.bound,hz,top_eq]
  have c : chunks z 0 21 8 = canon (signedAt u) 0 21 := by rw [← w]; exact chunks_eq D.half 8
  obtain ⟨c1,c2,c3⟩ := cut_canon ⟨1,10⟩ (signedAt u) 21
  simp only [degree_sel,show precision = 192 from rfl] at c1 c2 c3
  have sAll : Nat.mod (spanOf top u (above 448 top u)) (2^448-1) =
      ∑ i ∈ range 21, (signedAt u i).natAbs := by
    rw [D.span]; exact sum_all (by omega) D.small
  have sMain : Nat.mod (Nat.land (spanOf top u (above 448 top u)) keep) (2^448-1) =
      ∑ i ∈ range 21, if sel 10 i then (signedAt u i).natAbs else 0 := by
    rw [D.span,keep_eq]; exact sum_keep (by omega) D.small
  have sLow : Nat.mod (Nat.land u keepLow) (2^448-1) =
      ∑ i ∈ range 21, if sel 10 i then lane 448 u i % 2^192 else 0 := by
    rw [keepLow_eq]
    conv_lhs => arg 1; arg 1; rw [← lanes_lane D.bound]
    exact sum_low (by omega) fun i _ => lt i
  have sPos : Nat.mod (Nat.land (above 448 top u) keepLow) (2^448-1) =
      ∑ i ∈ range 21, if sel 10 i then (lane 448 u i-2^447) % 2^192 else 0 := by
    rw [D.pos,keepLow_eq]
    exact sum_low (by omega) fun i _ => (Nat.sub_le _ _).trans_lt (lt i)
  constructor
  · rw [c,Packed.fromDigits,c1,c2,Packed.mk.injEq]
    constructor
    · have k : (u &&& keepHigh) + raisedBias = e <<< 192 + topKeep := Nat.eq_of_beq_eq_true h3
      rw [keepHigh_eq,raisedBias_eq,valueBias_eq,topKeep_eq,Nat.shiftLeft_eq] at k
      rw [keep_high D.bound k,valueBias_eq]
    · have k : b <<< 192 + 2 * Nat.mod (Nat.land (above 448 top u) keepLow) (2^448-1) =
          Nat.mod (Nat.land (spanOf top u (above 448 top u)) keep) (2^448-1) +
          Nat.mod (Nat.land u keepLow) (2^448-1) := Nat.eq_of_beq_eq_true h4
      rw [sMain,sLow,sPos,Nat.shiftLeft_eq,← sum_add_distrib] at k
      have t : (∑ i ∈ range 21, if sel 10 i then (signedAt u i >>> 192).natAbs else 0) * 2^192 +
          2 * (∑ i ∈ range 21, if sel 10 i then (lane 448 u i-2^447) % 2^192 else 0) =
          ∑ i ∈ range 21, ((if sel 10 i then (signedAt u i).natAbs else 0) +
            if sel 10 i then lane 448 u i % 2^192 else 0) := by
        rw [sum_mul,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        have := abs_floor (lane 448 u i)
        split
        · rw [signedAt,mul_comm]; exact this
        · rfl
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos 192) (Nat.add_right_cancel (t.trans k.symm))
  · have k : (loss + (Nat.mod (Nat.land u keepLow) (2^448-1) +
        (Nat.mod (spanOf top u (above 448 top u)) (2^448-1) -
          Nat.mod (Nat.land (spanOf top u (above 448 top u)) keep) (2^448-1))) +
        (2^192-1)) / 2^192 = r := Nat.eq_of_beq_eq_true h5
    rw [sLow,sAll,sMain] at k
    have t : (∑ i ∈ range 21, if sel 10 i then
          (signedAt u i - ((signedAt u i >>> 192) <<< 192)).natAbs
          else (signedAt u i).natAbs) =
        (∑ i ∈ range 21, if sel 10 i then lane 448 u i % 2^192 else 0) +
        ((∑ i ∈ range 21, (signedAt u i).natAbs) -
          ∑ i ∈ range 21, if sel 10 i then (signedAt u i).natAbs else 0) := by
      have a : ∑ i ∈ range 21, (signedAt u i).natAbs =
          (∑ i ∈ range 21, if sel 10 i then 0 else (signedAt u i).natAbs) +
          ∑ i ∈ range 21, if sel 10 i then (signedAt u i).natAbs else 0 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by split <;> simp
      rw [a,Nat.add_sub_cancel,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      split
      · rw [signedAt,rest_low]; rfl
      · simp
    rw [c,c3,t,ceiling,unit_two,← k,Nat.add_sub_assoc (Nat.one_le_two_pow)]

theorem product_eq {ae ab ar be bb br e b r : ℕ}
    (h : productOK ae ab ar be bb br e b r = true) :
    Ball.product ⟨1,10⟩ (biased valueBias ae ab ar) (biased valueBias be bb br) =
      biased valueBias e b r := by
  rw [productOK,Bool.and_eq_true] at h
  obtain ⟨room,h⟩ := h
  have safe : ((biased valueBias ae ab ar).data.mul (biased valueBias be bb br).data).safe = true := by
    apply decide_eq_true
    rw [half_pow]
    exact Nat.le_of_ble_eq_true room
  set u := Nat.sub (Nat.add (Nat.mul ae be) productBias) (Nat.mul valueBias (Nat.add ae be)) with hu
  have hz : ((ae:ℤ)-(valueBias:ℤ)) * ((be:ℤ)-(valueBias:ℤ)) = (u:ℤ) - (top:ℤ) := by
    have ord : valueBias * (ae+be) ≤ ae*be + productBias := by
      by_contra q
      have z : u = 0 := Nat.sub_eq_zero_of_le (by exact (not_le.mp q).le)
      rw [z] at h
      revert h
      have : ∀ e b r l, roundOK 0 e b r l = false := by
        intro e b r l
        have : Nat.beq (Nat.land (spanOf top 0 (above 448 top 0)) high) 0 = false := by
          decide +kernel
        unfold roundOK
        dsimp only
        rw [this]
        simp only [Bool.false_and,Bool.and_false]
      rw [this]
      simp
    have v : (u:ℤ) = (ae*be+productBias:ℕ) - (valueBias*(ae+be):ℕ) := by
      rw [hu]; exact Nat.cast_sub ord
    rw [v,productBias_eq]
    push_cast
    ring
  obtain ⟨p,q⟩ := round_eq hz h
  rw [Ball.product]
  dsimp only
  rw [ite_eq_left (by rw [safe]; rfl)]
  rw [Ball.mk.injEq]
  exact ⟨p,q,rfl⟩

end Erdos1020.Slice.SignWitness.Strip
