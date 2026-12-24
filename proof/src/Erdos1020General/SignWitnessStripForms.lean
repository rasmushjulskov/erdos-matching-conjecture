import Erdos1020General.SignWitnessStripValues
import Erdos1020General.SignWitnessDyadSchedule

/-! Linear forms evaluated on packed words. The positive part and the
sum of absolute terms are ordinary natural sums. Their fields recover
the exact signed coefficients, the norm and the error. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Strip
open Rect
open Erdos1020.Dyad Finset Replay

/-- A row stores a 16-bit length and terms of 42 bits. -/
def item (row j : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight row (Nat.add 16 (Nat.mul 42 j))) (2^42)
def count (row : ℕ) : ℕ := Nat.mod row 65536
def termAt (row j : ℕ) : ℕ × ℤ := term (item row j)
def terms (row : ℕ) : Symbolic.Terms ℕ ℤ := (List.range (count row)).map (termAt row)

def sizeAt (row j : ℕ) : ℕ := Nat.shiftRight (item row j) 17
def oddAt (row j : ℕ) : ℕ := Nat.mod (Nat.shiftRight (item row j) 16) 2
def idAt (row j : ℕ) : ℕ := Nat.mod (item row j) 65536

/-- One extra high field counts the absolute coefficients. -/
def counted (word : ℕ → ℕ) (i : ℕ) : ℕ := Nat.add (word i) (2^2984)

def absSum (word : ℕ → ℕ) (row : ℕ) : ℕ :=
  total (fun j => Nat.mul (sizeAt row j) (force (counted word) (idAt row j))) (count row)

def posSum (word : ℕ → ℕ) (row : ℕ) : ℕ :=
  total (fun j => Nat.mul (Nat.mul (sizeAt row j) (Nat.sub 1 (oddAt row j)))
    (force (counted word) (idAt row j))) (count row)

def field (x : ℕ) : ℕ := Nat.mod (Nat.shiftRight x 456) (2^2528)

/-- Biased coordinates of the signed combination. -/
def combine (t p : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.mul 2 (field p)) (Nat.mul valueTop (Nat.succ (Nat.shiftRight t 2984))))
    (Nat.add (field t) (Nat.mul valueTop (Nat.mul 2 (Nat.shiftRight p 2984))))

def rowCheck (t : ℕ) : Bool :=
  and (Nat.beq (Nat.shiftRight t 3024) 0) (Nat.ble (Nat.succ (normOf t)) (2^223))

variable {word : ℕ → ℕ} {row : ℕ}

theorem errOf_eq (x : ℕ) : errOf x = x % 2^200 := rfl
theorem normOf_eq (x : ℕ) : normOf x = x/2^200 % 2^256 := by
  rw [← Nat.shiftRight_eq_div_pow]; rfl
theorem field_eq (x : ℕ) : field x = x/2^456 % 2^2528 := by
  rw [← Nat.shiftRight_eq_div_pow]; rfl
theorem counts_eq (x : ℕ) : Nat.shiftRight x 2984 = x/2^2984 := Nat.shiftRight_eq_div_pow x _
theorem counted_eq (i : ℕ) : counted word i = word i + 2^2984 := rfl

/-- Unique fields of a sum of bounded values. -/
theorem fields {e b u c : ℕ} (he : e < 2^200) (hb : b < 2^256) (hu : u < 2^2528) :
    let t := e + 2^200*b + 2^456*u + 2^2984*c
    errOf t = e ∧ normOf t = b ∧ field t = u ∧ Nat.shiftRight t 2984 = c := by
  intro t
  have p1 : (2:ℕ)^456 = 2^200*2^256 := by rw [← pow_add]
  have p2 : (2:ℕ)^2984 = 2^200*(2^256*2^2528) := by rw [← pow_add,← pow_add]
  have a : t = e + 2^200*(b + 2^256*(u + 2^2528*c)) := by
    change _ + _ + _ + _ = _
    rw [p1,p2]; ring
  have x : t/2^200 = b + 2^256*(u + 2^2528*c) := by
    rw [a,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt he,zero_add]
  have y : t/2^456 = u + 2^2528*c := by
    rw [p1,← Nat.div_div_eq_div_mul,x,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hb,zero_add]
  have z : t/2^2984 = c := by
    rw [show (2:ℕ)^2984 = 2^456*2^2528 by rw [← pow_add],← Nat.div_div_eq_div_mul,y,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hu,zero_add]
  refine ⟨?_,?_,?_,?_⟩
  · rw [errOf_eq,a,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt he]
  · rw [normOf_eq,x,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]
  · rw [field_eq,y,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
  · rw [counts_eq,z]

theorem word_split (w : ℕ) : w = errOf w + 2^200*normOf w + 2^456*coords w := by
  change w = w % 2^200 + 2^200*((w >>> 200) % 2^256) + 2^456*(w >>> 456)
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show (2:ℕ)^456 = 2^200*2^256 by rw [← pow_add],← Nat.div_div_eq_div_mul]
  have a := Nat.mod_add_div w (2^200)
  have b := Nat.mod_add_div (w/2^200) (2^256)
  rw [mul_assoc,add_assoc,← mul_add,b,a]

theorem coords_lt {w : ℕ} (h : Fits w) : coords w < 2^2464 := by
  change w >>> 456 < _
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h.size)

/-- A nonnegative combination of counted words, field by field. -/
theorem weighted_fields {n : ℕ} (a : ℕ → ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, Fits (word (f j)))
    (small : Nat.shiftRight (∑ j ∈ range n, a j * counted word (f j)) 2984 < 2^40) :
    let t := ∑ j ∈ range n, a j * counted word (f j)
    errOf t = ∑ j ∈ range n, a j * errOf (word (f j)) ∧
    normOf t = ∑ j ∈ range n, a j * normOf (word (f j)) ∧
    field t = ∑ j ∈ range n, a j * coords (word (f j)) ∧
    Nat.shiftRight t 2984 = ∑ j ∈ range n, a j := by
  intro t
  have e : t = (∑ j ∈ range n, a j * errOf (word (f j))) +
      2^200*(∑ j ∈ range n, a j * normOf (word (f j))) +
      2^456*(∑ j ∈ range n, a j * coords (word (f j))) + 2^2984*(∑ j ∈ range n, a j) := by
    simp only [t,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [counted_eq]
    conv_lhs => rw [word_split (word (f j))]
    ring
  have c : ∑ j ∈ range n, a j < 2^40 := by
    have g : 2^2984*(∑ j ∈ range n, a j) ≤ t := by rw [e]; exact Nat.le_add_left _ _
    have s : t/2^2984 < 2^40 := by rw [← Nat.shiftRight_eq_div_pow]; exact small
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _) |>.mpr (by rw [mul_comm]; exact g)).trans_lt s
  have bnd (g : ℕ → ℕ) (k : ℕ) (hg : ∀ j < n, g j < 2^k) :
      ∑ j ∈ range n, a j * g j < 2^(40+k) := by
    have s : ∑ j ∈ range n, a j * g j ≤ (∑ j ∈ range n, a j) * 2^k := by
      rw [sum_mul]
      exact sum_le_sum fun j hj => Nat.mul_le_mul_left _ (hg j (mem_range.mp hj)).le
    refine s.trans_lt ?_
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right c (Nat.two_pow_pos k)
  have r := fields (c := ∑ j ∈ range n, a j)
    (bnd _ 160 fun j hj => (hf j hj).err)
    ((bnd _ 216 fun j hj => (hf j hj).norm))
    ((bnd _ 2464 fun j hj => coords_lt (hf j hj)).trans (Nat.pow_lt_pow_right (by omega) (by omega)))
  rw [← e] at r
  exact r

theorem sign_term (row j : ℕ) :
    (termAt row j).2 = 2*((sizeAt row j * (1-oddAt row j):ℕ):ℤ) - (sizeAt row j:ℕ) ∧
    (termAt row j).2.natAbs = sizeAt row j ∧ (termAt row j).1 = idAt row j := by
  have a : sizeAt row j = item row j >>> 16 / 2 := by
    change item row j >>> 17 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  have b : oddAt row j = item row j >>> 16 % 2 := rfl
  have c : (termAt row j).2 = Replay.signed (item row j >>> 16) := rfl
  rw [c,Replay.signed,a,b]
  obtain h | h := Nat.mod_two_eq_zero_or_one (item row j >>> 16)
  · rw [h,ite_eq_left rfl]
    refine ⟨by push_cast; ring,Int.natAbs_natCast _,rfl⟩
  · rw [h,ite_eq_right (by omega)]
    refine ⟨by push_cast; ring,by rw [Int.natAbs_neg,Int.natAbs_natCast],rfl⟩

theorem form_sum (v : Values) (l : List ℕ) (g : ℕ → ℕ × ℤ) (hv : ∀ i, (v i).ok = true) :
    Replay.form v (l.map g) =
      ⟨⟨(l.map fun j => (v (g j).1).data.z * (g j).2).sum,
        (l.map fun j => (v (g j).1).data.bound * (g j).2.natAbs).sum⟩,
        (l.map fun j => (v (g j).1).err * (g j).2.natAbs).sum,true⟩ := by
  induction l with
  | nil => simp [Replay.form,Ball.literal,Packed.scalar]
  | cons j l ih =>
    change ((v (g j).1).times (g j).2).add (Replay.form v (l.map g)) = _
    rw [ih]
    simp [Ball.times,Ball.add,Packed.times,Packed.add,hv]

theorem ball_z {w : ℕ} (h : Fits w) : (ballAt w).data.z = unfold6 (coord (coords w)) :=
  slots_eq (coords_lt h)

theorem unfold_sum {n : ℕ} (c : ℕ → ℤ) (d : ℕ → ℕ → ℤ) :
    unfold6 (fun k => ∑ j ∈ range n, c j * d j k) = ∑ j ∈ range n, c j * unfold6 (d j) := by
  simp only [unfold6,wide,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  · simp

/-- The word recombined from both sums is the exact frozen linear form. -/
theorem row_form (hf : ∀ i, Fits (word i)) (ok : rowCheck (absSum word row) = true) :
    Replay.form (fun i => ballAt (word i)) (terms row) =
      biased valueBias (moves valueSteps (combine (absSum word row) (posSum word row)))
        (normOf (absSum word row)) (errOf (absSum word row)) := by
  rw [rowCheck,Bool.and_eq_true] at ok
  obtain ⟨h1,h2⟩ := ok
  set n := count row
  let a := sizeAt row
  let p := fun j => sizeAt row j * (1-oddAt row j)
  let f := idAt row
  have eT : absSum word row = ∑ j ∈ range n, a j * counted word (f j) := by
    rw [absSum,total_eq]; simp only [force_eq]; rfl
  have eP : posSum word row = ∑ j ∈ range n, p j * counted word (f j) := by
    rw [posSum,total_eq]; simp only [force_eq]; rfl
  have lT : Nat.shiftRight (absSum word row) 2984 < 2^40 := by
    have := shift_lt h1
    change absSum word row >>> 2984 < _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact this)
  have le : posSum word row ≤ absSum word row := by
    rw [eT,eP]
    refine sum_le_sum fun j _ => Nat.mul_le_mul_right _ ?_
    exact (Nat.mul_le_mul_left _ (Nat.sub_le 1 _)).trans (by rw [mul_one])
  have lP : Nat.shiftRight (posSum word row) 2984 < 2^40 := by
    refine lt_of_le_of_lt ?_ lT
    rw [counts_eq,counts_eq]
    exact Nat.div_le_div_right le
  rw [eT] at lT
  rw [eP] at lP
  obtain ⟨t1,t2,t3,t4⟩ := weighted_fields a f (fun j _ => hf (f j)) lT
  obtain ⟨_,_,p3,p4⟩ := weighted_fields p f (fun j _ => hf (f j)) lP
  rw [← eT] at t1 t2 t3 t4
  rw [← eP] at p3 p4
  let c := fun j => (termAt row j).2
  have hc (j : ℕ) : c j = 2*(p j:ℤ) - a j := (sign_term row j).1
  have hn (j : ℕ) : (c j).natAbs = a j := (sign_term row j).2.1
  let m := fun k => ∑ j ∈ range n, c j * coord (coords (word (f j))) k
  have hm : ∀ k < 11, (m k).natAbs < 2^223 := by
    intro k hk
    have s : (m k).natAbs ≤ ∑ j ∈ range n, a j * normOf (word (f j)) := by
      refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      rw [Int.natAbs_mul,hn]
      exact Nat.mul_le_mul_left _ ((hf (f j)).digits k hk)
    have q : normOf (absSum word row) < 2^223 := Nat.le_of_ble_eq_true h2
    rw [t2] at q
    omega
  have u : combine (absSum word row) (posSum word row) =
      lanes 224 (fun k => (m k + (2^223:ℕ)).toNat) 11 := by
    have cast (g : ℕ → ℕ) : ((lanes 224 g 11:ℕ):ℤ) = ∑ k ∈ range 11, (g k:ℤ)*(2:ℤ)^(224*k) := by
      rw [lanes]; push_cast; rfl
    have cw (j : ℕ) : ((coords (word (f j)):ℕ):ℤ) =
        ∑ k ∈ range 11, (coord (coords (word (f j))) k + (2^223:ℕ))*(2:ℤ)^(224*k) := by
      conv_lhs => rw [← lanes_lane (w := 224) (n := 11) (coords_lt (hf (f j)))]
      rw [cast]
      exact sum_congr rfl fun k _ => by rw [coord,sub_add_cancel]
    have ct : ((valueTop:ℕ):ℤ) = ∑ k ∈ range 11, ((2^223:ℕ):ℤ)*(2:ℤ)^(224*k) := by
      rw [valueTop_eq,cast]
    have key : ((lanes 224 (fun k => (m k + (2^223:ℕ)).toNat) 11:ℕ):ℤ) +
        (field (absSum word row) + valueTop*(2*Nat.shiftRight (posSum word row) 2984):ℕ) =
        (2*field (posSum word row) + valueTop*(Nat.shiftRight (absSum word row) 2984+1):ℕ) := by
      rw [cast,t3,t4,p3,p4]
      have r : ∑ k ∈ range 11, (((m k + (2^223:ℕ)).toNat:ℕ):ℤ)*(2:ℤ)^(224*k) =
          (∑ j ∈ range n, c j * ∑ k ∈ range 11, coord (coords (word (f j))) k*(2:ℤ)^(224*k)) +
          valueTop := by
        have z : ∑ k ∈ range 11, (((m k + (2^223:ℕ)).toNat:ℕ):ℤ)*(2:ℤ)^(224*k) =
            ∑ k ∈ range 11, (m k*(2:ℤ)^(224*k) + ((2^223:ℕ):ℤ)*(2:ℤ)^(224*k)) := by
          refine sum_congr rfl fun k hk => ?_
          have := hm k (mem_range.mp hk)
          rw [Int.toNat_of_nonneg (by omega),add_mul]
        rw [z,sum_add_distrib,← ct]
        congr 1
        simp only [m,mul_sum,sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      rw [r]
      have w (j : ℕ) : ∑ k ∈ range 11, coord (coords (word (f j))) k*(2:ℤ)^(224*k) =
          (coords (word (f j)):ℤ) - valueTop := by
        rw [cw,ct,← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by ring
      simp only [w,hc]
      push_cast
      simp only [mul_sum,sub_mul,mul_sub,sum_sub_distrib,mul_assoc]
      have s1 : ∑ x ∈ range n, 2*((p x:ℤ)*(valueTop:ℤ)) = (valueTop:ℤ)*(2*∑ x ∈ range n, (p x:ℤ)) := by
        rw [mul_sum,mul_sum]; exact sum_congr rfl fun j _ => by ring
      have s2 : ∑ x ∈ range n, (a x:ℤ)*(valueTop:ℤ) = (valueTop:ℤ)*∑ x ∈ range n, (a x:ℤ) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [s1,s2]
      simp only [← mul_sum]
      ring
    change (2*field (posSum word row) + valueTop*(Nat.shiftRight (absSum word row) 2984+1)) -
      (field (absSum word row) + valueTop*(2*Nat.shiftRight (posSum word row) 2984)) = _
    exact Nat.sub_eq_of_eq_add (by exact_mod_cast key.symm)
  have ul (k : ℕ) (hk : k < 11) : (m k + (2^223:ℕ)).toNat < 2^224 := by
    have := hm k hk
    omega
  have uz : ((moves valueSteps (combine (absSum word row) (posSum word row)):ℕ):ℤ) -
      (valueBias:ℤ) = ∑ j ∈ range n, c j * (ballAt (word (f j))).data.z := by
    have lt : lanes 224 (fun k => (m k + (2^223:ℕ)).toNat) 11 < 2^2464 := lanes_lt ul
    rw [u,slots_eq lt]
    simp only [ball_z (hf _)]
    rw [← unfold_sum]
    simp only [unfold6]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    congr 1
    by_cases s : sel 10 i = true
    · rw [ite_eq_left s,ite_eq_left s]
      have g : i < 1*10+1 := by
        by_contra q; rw [past_six (by omega)] at s; exact absurd s (by simp)
      have k := (valueShape.outside i g s).1
      rw [coord,lane_lanes ul k,Int.toNat_of_nonneg (by have := hm _ k; omega)]
      exact add_sub_cancel_right _ _
    · rw [ite_eq_right s,ite_eq_right s]
  rw [terms,form_sum _ _ _ (fun _ => rfl)]
  simp only [list_sum]
  rw [biased,Ball.mk.injEq,Packed.mk.injEq]
  refine ⟨⟨?_,?_⟩,?_,rfl⟩
  · rw [uz]
    refine sum_congr rfl fun j _ => ?_
    rw [(sign_term row j).2.2,mul_comm]
  · rw [t2]
    refine sum_congr rfl fun j _ => ?_
    rw [(sign_term row j).2.2,(sign_term row j).2.1,mul_comm]
    rfl
  · rw [t1]
    refine sum_congr rfl fun j _ => ?_
    rw [(sign_term row j).2.2,(sign_term row j).2.1,mul_comm]
    rfl

end Erdos1020.Slice.SignWitness.Strip
end
