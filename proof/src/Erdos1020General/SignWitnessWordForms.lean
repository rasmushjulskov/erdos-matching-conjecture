import Erdos1020General.SignWitnessWordValue

/-! Numerators and coefficients. One sum over the terms of a numerator
gives its positive part below bit 768 and its negative part above it. The
product with the reciprocal is checked without storing the numerator. -/

set_option exponentiation.threshold 2000

noncomputable section
namespace Erdos1020.Slice.SignWitness.Word
open Erdos1020.Dyad Finset Replay

/-! Terms of the shared table: a 16-bit index, a sign and a size. -/

def sizeAt (t : ℕ) : ℕ := Nat.shiftRight t 17
def oddAt (t : ℕ) : ℕ := Nat.mod (Nat.shiftRight t 16) 2
def idAt (t : ℕ) : ℕ := Nat.mod t 65536

theorem sign_term (t : ℕ) :
    (term t).2 = ((sizeAt t*(1-oddAt t):ℕ):ℤ) - (sizeAt t*oddAt t:ℕ) ∧
    (term t).2.natAbs = sizeAt t*(1-oddAt t) + sizeAt t*oddAt t ∧ (term t).1 = idAt t := by
  have a : sizeAt t = t >>> 16 / 2 := by
    change t >>> 17 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
  have b : oddAt t = t >>> 16 % 2 := rfl
  refine ⟨?_,?_,rfl⟩
  · change Replay.signed (t >>> 16) = _
    rw [a,b,Replay.signed]
    obtain h | h : t >>> 16 % 2 = 0 ∨ t >>> 16 % 2 = 1 := by omega
    · rw [ite_eq_left h,h]; simp
    · rw [ite_eq_right (by omega),h]; simp
  · change (Replay.signed (t >>> 16)).natAbs = _
    rw [a,b,Replay.signed]
    generalize t >>> 16 = u
    obtain h | h : u % 2 = 0 ∨ u % 2 = 1 := by omega
    · rw [ite_eq_left h,h,Int.natAbs_natCast]; simp
    · rw [ite_eq_right (by omega),h,Int.natAbs_neg,Int.natAbs_natCast]; simp

theorem size_lt {b x i : ℕ} (hb : b ≤ 64) : sizeAt (slot b x i) < 2^47 := by
  change slot b x i >>> 17 < _
  rw [Nat.shiftRight_eq_div_pow]
  refine Nat.div_lt_of_lt_mul ((slot_lt b x i).trans_le ?_)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) hb

def termSum (word : ℕ → ℕ) (b row n : ℕ) : ℕ :=
  total (fun j => force (fun t => Nat.mul (Nat.shiftLeft (sizeAt t) (Nat.mul 768 (oddAt t)))
    (force word (idAt t))) (slot b row j)) n

/-- Both parts of a numerator, for the run `x` of the shared table. -/
def rowSum (word : ℕ → ℕ) (b items x : ℕ) : ℕ :=
  force (fun n => force (fun row => termSum word b row n)
    (cut b items (Nat.shiftRight x 16) n)) (Nat.mod x 65536)

variable {word : ℕ → ℕ}

def weighted (a : ℕ → ℕ) (word : ℕ → ℕ) (n : ℕ) : ℕ := ∑ j ∈ range n, a j*word j

theorem word_split (w : ℕ) : w = low w + 2^256*high w := by
  rw [low_eq,high_eq]; exact (Nat.mod_add_div w _).symm

theorem split_sum (a v : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range n, a j*v j = (∑ j ∈ range n, a j*low (v j)) + 2^256*∑ j ∈ range n, a j*high (v j) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [word_split (v j)]
  ring

theorem sum_bound {a v : ℕ → ℕ} {n k : ℕ} (hn : n < 2^16) (ha : ∀ j < n, a j < 2^47)
    (hv : ∀ j < n, v j < 2^k) : ∑ j ∈ range n, a j*v j < 2^(63+k) := by
  have s : ∑ j ∈ range n, a j*v j ≤ ∑ _j ∈ range n, 2^(47+k) := by
    refine sum_le_sum fun j hj => ?_
    rw [pow_add]
    exact Nat.mul_le_mul (ha j (mem_range.mp hj)).le (hv j (mem_range.mp hj)).le
  rw [sum_const,card_range,smul_eq_mul] at s
  refine s.trans_lt ?_
  rw [show 63+k = 16+(47+k) by ring,pow_add 2 16]
  exact Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos _)

/-- The two fields of a bounded sum. -/
theorem sum_fields {a v : ℕ → ℕ} {n : ℕ} (hn : n < 2^16) (ha : ∀ j < n, a j < 2^47)
    (hv : ∀ j < n, Fits (v j)) :
    low (∑ j ∈ range n, a j*v j) = ∑ j ∈ range n, a j*low (v j) ∧
    high (∑ j ∈ range n, a j*v j) = ∑ j ∈ range n, a j*high (v j) ∧
    ∑ j ∈ range n, a j*v j < 2^768 := by
  have e := sum_bound hn ha fun j h => (hv j h).err
  have z := sum_bound hn ha fun j h => (hv j h).value
  have e : ∑ j ∈ range n, a j*low (v j) < 2^256 :=
    e.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [split_sum]
  refine ⟨?_,?_,?_⟩
  · rw [low_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt e]
  · rw [high_eq,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt e,zero_add]
  · have p : (2:ℕ)^(63+255) = 2^318 := rfl
    rw [p] at z
    omega

theorem form_list (v : ℕ → ℕ) (l : List ℕ) :
    Replay.form (balls v) (l.map term) =
      ⟨⟨(l.map fun t => ((sizeAt t*(1-oddAt t)*high (v (idAt t)):ℕ):ℤ)).sum -
          (l.map fun t => ((sizeAt t*oddAt t*high (v (idAt t)):ℕ):ℤ)).sum,
        (l.map fun t => sizeAt t*(1-oddAt t)*high (v (idAt t))).sum +
          (l.map fun t => sizeAt t*oddAt t*high (v (idAt t))).sum⟩,
        (l.map fun t => sizeAt t*(1-oddAt t)*low (v (idAt t))).sum +
          (l.map fun t => sizeAt t*oddAt t*low (v (idAt t))).sum,true⟩ := by
  induction l with
  | nil => simp [Replay.form,Ball.literal,Packed.scalar]
  | cons t l ih =>
    rw [List.map_cons]
    change ((balls v (term t).1).times (term t).2).add (Replay.form (balls v) (l.map term)) = _
    obtain ⟨a,b,c⟩ := sign_term t
    rw [ih,c]
    simp only [balls,ballAt,Ball.times,Ball.add,Packed.times,Packed.add,b,List.map_cons,
      List.sum_cons,Bool.and_true,Ball.mk.injEq,Packed.mk.injEq,and_true]
    rw [a]
    refine ⟨⟨?_,?_⟩,?_⟩
    · push_cast; ring
    · ring
    · ring

theorem list_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ j ∈ range n, f j := rfl

/-- The four numbers read from one row sum. -/
theorem row_form {b items x : ℕ} (hb : b ≤ 64) (hw : ∀ i, Fits (word i)) :
    let s := rowSum word b items x
    let p := Nat.mod s (2^768)
    let n := Nat.shiftRight s 768
    Replay.form (balls word) (Replay.block (fun j => term (slot b items j)) x) =
      ⟨⟨(high p:ℤ)-(high n:ℤ),high (p+n)⟩,low (p+n),true⟩ ∧
    high (p+n) = high p + high n := by
  intro s p n
  set k := x%65536
  have hk : k < 2^16 := Nat.mod_lt _ (by omega)
  let t (j : ℕ) := slot b items (x >>> 16+j)
  let v (j : ℕ) := word (idAt (t j))
  let a (j : ℕ) := sizeAt (t j)*(1-oddAt (t j))
  let c (j : ℕ) := sizeAt (t j)*oddAt (t j)
  have odd (j : ℕ) : oddAt (t j) < 2 := Nat.mod_lt _ (by omega)
  have es : s = (∑ j ∈ range k, a j*v j) + 2^768*∑ j ∈ range k, c j*v j := by
    change rowSum word b items x = _
    rw [rowSum,force_eq,force_eq]
    change termSum word b (cut b items (x >>> 16) k) k = _
    rw [termSum,total_eq,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [force_eq,force_eq,cut_slot (mem_range.mp hj)]
    change (sizeAt (t j) <<< (768*oddAt (t j)))*v j = _
    rw [Nat.shiftLeft_eq]
    obtain h | h : oddAt (t j) = 0 ∨ oddAt (t j) = 1 := by have := odd j; omega
    · simp only [a,c,h]; simp
    · simp only [a,c,h]; simp; ring
  have cap (u w : ℕ) (h : w ≤ 1) : u*w ≤ u := (Nat.mul_le_mul_left u h).trans_eq (mul_one u)
  have ha : ∀ j < k, a j < 2^47 := fun j _ =>
    (cap _ _ (Nat.sub_le _ _)).trans_lt (size_lt hb)
  have hc : ∀ j < k, c j < 2^47 := fun j _ =>
    (cap _ _ (Nat.le_of_lt_succ (odd j))).trans_lt (size_lt hb)
  have hv : ∀ j < k, Fits (v j) := fun j _ => hw _
  obtain ⟨a1,a2,a3⟩ := sum_fields hk ha hv
  obtain ⟨c1,c2,_⟩ := sum_fields hk hc hv
  have ep : p = ∑ j ∈ range k, a j*v j := by
    change s % 2^768 = _
    rw [es,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a3]
  have en : n = ∑ j ∈ range k, c j*v j := by
    change s >>> 768 = _
    rw [Nat.shiftRight_eq_div_pow,es,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt a3,zero_add]
  have both : p+n = ∑ j ∈ range k, sizeAt (t j)*v j := by
    rw [ep,en,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [a,c]
    rw [← add_mul,← mul_add,show 1-oddAt (t j)+oddAt (t j) = 1 by have := odd j; omega,mul_one]
  obtain ⟨d1,d2,_⟩ := sum_fields hk (fun j _ => size_lt (x := items) (i := x >>> 16+j) hb) hv
  have add (f : ℕ → ℕ) : ∑ j ∈ range k, sizeAt (t j)*f j =
      ∑ j ∈ range k, a j*f j + ∑ j ∈ range k, c j*f j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [a,c]
    rw [← add_mul,← mul_add,show 1-oddAt (t j)+oddAt (t j) = 1 by have := odd j; omega,mul_one]
  have h1 : high (p+n) = high p + high n := by
    rw [both,ep,en,a2,c2]
    exact d2.trans (add _)
  have l1 : low (p+n) = low p + low n := by
    rw [both,ep,en,a1,c1]
    exact d1.trans (add _)
  refine ⟨?_,h1⟩
  have e : Replay.block (fun j => term (slot b items j)) x = ((List.range k).map t).map term := by
    rw [Replay.block,part,List.range'_eq_map_range,List.map_map,List.map_map]
    rfl
  rw [e,form_list,h1,l1,ep,en,a1,a2,c1,c2]
  simp only [List.map_map]
  have r (f : ℕ → ℕ) : ((List.range k).map fun j => ((f j:ℕ):ℤ)).sum = ((∑ j ∈ range k, f j:ℕ):ℤ) := by
    rw [← list_range,Nat.cast_list_sum,List.map_map]
    rfl
  rw [Ball.mk.injEq,Packed.mk.injEq]
  exact ⟨⟨congrArg₂ _ (r _) (r _),rfl⟩,rfl,rfl⟩

/-! Signed coefficients: an error, a sign at bit 256 and a size above it. -/

def sizeOf (v : ℕ) : ℕ := Nat.shiftRight v 257
def signOf (v : ℕ) : ℕ := Nat.mod (Nat.shiftRight v 256) 2
def signedAt (v : ℕ) : Ball :=
  ⟨⟨((sizeOf v*(1-signOf v):ℕ):ℤ)-(sizeOf v*signOf v:ℕ),sizeOf v⟩,low v,true⟩

theorem sign_lt (v : ℕ) : signOf v < 2 := Nat.mod_lt _ (by omega)

theorem zero_signed : signedAt 0 = Ball.literal 0 := ball_eq (by decide +kernel)

def coeffCheck (s h v : ℕ) : Bool :=
  force (fun p => force (fun n => force (fun t =>
    and (Nat.beq (Nat.shiftRight (Nat.mul (high t) (high h)) 447) 0) <|
    and (Nat.beq (Nat.shiftRight v 512) 0) <|
    and (Nat.beq (Nat.shiftRight (low v) 190) 0) <|
    force (fun q =>
      and (Nat.beq (Nat.add (Nat.shiftRight q 192) (Nat.mul (sizeOf v) (signOf v)))
        (Nat.add (2^255) (Nat.mul (sizeOf v) (Nat.sub 1 (signOf v)))))
      (Nat.beq (low v) (paid (Nat.add (Nat.add (Nat.mul (low t) (Nat.add (high h) (low h)))
        (Nat.mul (high t) (low h))) (Nat.mod q (2^192))))))
    (Nat.sub (Nat.add (Nat.mul (high p) (high h)) (2^447)) (Nat.mul (high n) (high h))))
    (Nat.add p n)) (Nat.shiftRight s 768)) (Nat.mod s (2^768))

theorem coeff_eq {s h v : ℕ} (ok : coeffCheck s h v = true) :
    let p := Nat.mod s (2^768)
    let n := Nat.shiftRight s 768
    high (p+n) = high p + high n →
    Ball.product ⟨1,0⟩ ⟨⟨(high p:ℤ)-(high n:ℤ),high (p+n)⟩,low (p+n),true⟩ (ballAt h) =
      signedAt v ∧ low v < 2^190 ∧ sizeOf v < 2^255 := by
  intro p n add
  simp only [coeffCheck,force_eq,Bool.and_eq_true] at ok
  obtain ⟨a,b,c,d,e⟩ := ok
  have a : high (p+n)*high h < 2^447 := shift_lt a
  have b : v < 2^512 := shift_lt b
  have d := Nat.eq_of_beq_eq_true d
  have e := Nat.eq_of_beq_eq_true e
  rw [paid_eq] at e
  set q := high p*high h + 2^447 - high n*high h with hq
  change q >>> 192 + sizeOf v*signOf v = 2^255 + sizeOf v*(1-signOf v) at d
  change low v = ceiling (low (p+n)*(high h+low h)+high (p+n)*low h+q%2^192) unit at e
  rw [Nat.shiftRight_eq_div_pow] at d
  have le : high n*high h < 2^447 := by
    refine (Nat.mul_le_mul_right _ ?_).trans_lt a
    rw [add]; exact Nat.le_add_left _ _
  have z : ((high p:ℤ)-(high n:ℤ))*(high h:ℤ) = (q:ℤ) - 2^447 := by
    have : (q:ℤ) = (high p*high h:ℕ) + 2^447 - (high n*high h:ℕ) := by
      rw [hq,Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]; push_cast; ring
  have t : (2:ℤ)^447 = 2^255*2^192 := (pow_add 2 255 192)
  have y : ((q:ℤ)-2^447) >>> 192 = ((q/2^192:ℕ):ℤ) - 2^255 := by
    have u : (2:ℤ)^447 = 2^255*((2^192:ℕ):ℤ) := by rw [Nat.cast_pow,Nat.cast_ofNat]; exact t
    rw [Int.shiftRight_eq_div_pow,u,sub_eq_add_neg,← neg_mul,Int.natCast_ediv]
    generalize hk : ((2^192:ℕ):ℤ) = k
    have pos : k ≠ 0 := by
      rw [← hk]; exact_mod_cast (Nat.two_pow_pos 192).ne'
    rw [Int.add_mul_ediv_right _ _ pos,← sub_eq_add_neg]
  have w : ((q/2^192:ℕ):ℤ) - 2^255 =
      ((sizeOf v*(1-signOf v):ℕ):ℤ)-(sizeOf v*signOf v:ℕ) := by
    have f := congrArg (Nat.cast : ℕ → ℤ) d
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at f
    linear_combination f
  refine ⟨?_,shift_lt c,?_⟩
  · rw [ballAt,product_scalar a,z,y,left_nat]
    have r : ((q:ℤ)-2^447-(((q/2^192:ℕ):ℤ)-2^255)*2^192).natAbs = q%2^192 := by
      have f := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod q (2^192))
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at f
      have g : (q:ℤ)-2^447-(((q/2^192:ℕ):ℤ)-2^255)*2^192 = ((q%2^192:ℕ):ℤ) := by
        rw [t]; linear_combination -f
      rw [g,Int.natAbs_natCast]
    rw [r,← e,w,signedAt]
    have m : (((sizeOf v*(1-signOf v):ℕ):ℤ)-(sizeOf v*signOf v:ℕ)).natAbs = sizeOf v := by
      obtain g | g : signOf v = 0 ∨ signOf v = 1 := by have := sign_lt v; omega
      · rw [g]; simp
      · rw [g]; simp
    rw [m]
  · change v >>> 257 < _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact b)

def coeffOK (word : ℕ → ℕ) (b items : ℕ) (runs h coeff : ℕ → ℕ) (i : ℕ) : Bool :=
  force (fun s => coeffCheck s (force h i) (coeff i)) (rowSum word b items (runs i))

theorem coeffs_every {b items n : ℕ} {runs h coeff : ℕ → ℕ} (hb : b ≤ 64)
    (hw : ∀ i, Fits (word i)) (ok : Holds (coeffOK word b items runs h coeff) 0 n) :
    every (checkBall (fun i => Ball.product ⟨1,0⟩ (Replay.form (balls word)
      (Replay.block (fun j => term (slot b items j)) (runs i))) (balls h i))
      (fun i => signedAt (coeff i))) 0 n = true := by
  apply Holds.every
  intro i u v
  have e := ok i u v
  simp only [coeffOK,force_eq] at e
  obtain ⟨a,c⟩ := row_form (items := items) (x := runs i) hb hw
  change sameBall (Ball.product _ _ (ballAt (h i))) (signedAt (coeff i)) = true
  rw [a,(coeff_eq e c).1]
  simp [sameBall]

/-! The complete coefficient table of the frozen verifier. -/

open Erdos1020.Symbolic (Power)

theorem coefficients_ok {inputs : Inputs} {c : Compiled} {ps : Array Power}
    {out inv cEdge cOut cWord runs coeff : ℕ → ℕ} {b items m k n d q : ℕ} (hb : b ≤ 64)
    (shape : c.numerators = ⟨ps,vec n fun i => Replay.block (fun j => term (slot b items j)) (runs i)⟩)
    (chain : c.powers.evaluate ⟨1,0⟩ inputs.read = vec m (balls (picked k word out)))
    (hf : ∀ i, Fits (picked k word out i))
    (den : (values ⟨1,0⟩ inputs c.denom c.denomPowers).map (Ball.inverse ⟨1,0⟩) = vec d (balls inv))
    (divs : c.divisors = stage q (fun i => pair (cEdge i)) n cOut)
    (head : Nat.beq (cWord 0) oneWord = true)
    (nodes : Holds (nodeOK (clip d oneWord inv) cEdge cWord) 0 q)
    (h : Holds (coeffOK (clip m oneWord (picked k word out)) b items runs (picked q cWord cOut) coeff) 0 n) :
    coefficients ⟨1,0⟩ inputs c = vec n (fun i => signedAt (coeff i)) := by
  refine via_coefficients (y := balls inv) (h := balls (picked q cWord cOut))
    (x := fun i => Replay.form (balls (clip m oneWord (picked k word out)))
      (Replay.block (fun j => term (slot b items j)) (runs i))) ?_ den ?_ ?_
  · rw [shape]
    refine via_form chain ?_
    rw [Replay.every,List.all_eq_true]
    intro i _
    rw [checkBall,dotAt,get_balls]
    simp [sameBall]
  · rw [divs,get_balls]
    exact stage_ok head nodes n cOut
  · exact coeffs_every hb (fun i => clip_all (fun i _ => hf i) one_fit i) h

#print axioms row_form
#print axioms coeff_eq
#print axioms coefficients_ok
end Erdos1020.Slice.SignWitness.Word
end
