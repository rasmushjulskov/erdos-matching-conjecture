import Erdos1020General.SignWitnessStripColumns
import Erdos1020General.SignWitnessStripInverse
import Erdos1020General.SignWitnessDyadSchedule

/-! Join the packed checks to the stages of the frozen verifier. Factor
lists are compared as numerals: a list is a number in a small base whose
digits are the indices increased by one. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Strip
open Rect
open Erdos1020.Dyad Finset Replay
open Erdos1020.Symbolic (Power Linear)

/-! Parameters and shared powers. -/

def inputsOf (p : ℕ → ℕ) : Inputs :=
  ⟨ballAt (p 0),ballAt (p 1),ballAt (p 2),ballAt (p 3),ballAt (p 4),ballAt (p 5),ballAt (p 6)⟩

def argument (p : ℕ → ℕ) (i : ℕ) : ℕ := p (Nat.sub 6 (Nat.sub 6 i))

theorem read_inputs (p : ℕ → ℕ) : (inputsOf p).read = balls (argument p) := by
  funext i
  obtain h | h : i < 6 ∨ 6 ≤ i := by omega
  · interval_cases i <;> rfl
  · obtain ⟨k,rfl⟩ : ∃ k, i = k+6 := ⟨i-6,by omega⟩
    change ballAt (p 6) = ballAt (p (6-(6-(k+6))))
    rw [show 6-(6-(k+6)) = 6 by omega]

variable {args edge word out : ℕ → ℕ} {n m : ℕ}

theorem stage_ok (head : Nat.beq (word 0) oneWord = true)
    (h : Holds (nodeOK args edge word) 0 n) (m : ℕ) (out : ℕ → ℕ) :
    (stage n (fun i => pair (edge i)) m out).evaluate ⟨1,10⟩ (balls args) =
      vec m (pick n (balls word) out) :=
  stage_eq (v := balls word) (by rw [balls,Nat.eq_of_beq_eq_true head,one_ball])
    (nodes_trial h) m out

theorem stage_fit (head : Nat.beq (word 0) oneWord = true)
    (h : Holds (nodeOK args edge word) 0 n) (m : ℕ) (out : ℕ → ℕ) (i : ℕ) :
    Fits (named m n out word i) := by
  have f := nodes_fit (by rw [Nat.eq_of_beq_eq_true head]; decide +kernel) h
  exact clip_fit (fun i _ => clip_fit f (out i)) i

/-- The words multiplied into each numerator. -/
def picked (n : ℕ) (word out : ℕ → ℕ) (i : ℕ) : ℕ := clip (Nat.succ n) word (out i)

theorem picked_eq (n : ℕ) (word out : ℕ → ℕ) : pick n (balls word) out = balls (picked n word out) := by
  funext i
  exact congrFun (clip_get (n+1) word) (out i)

/-! Denominators. -/

def denOK (word row a r : ℕ → ℕ) (t : ℕ → Steps) (i : ℕ) : Bool :=
  force (fun x => force (fun p =>
    and (rowCheck x) <|
    and (Nat.beq (coords (a i)) (combine x p)) <|
    and (Nat.beq (normOf (a i)) (normOf x)) <|
    and (Nat.beq (errOf (a i)) (errOf x)) <|
    inverseOK (a i) (r i) (t i)) (posSum word (row i))) (absSum word (row i))

theorem den_eq {row a r : ℕ → ℕ} {t : ℕ → Steps} {i : ℕ} (hf : ∀ i, Fits (word i))
    (h : denOK word row a r t i = true) :
    Ball.inverse ⟨1,10⟩ (Replay.form (balls word) (terms (row i))) = ballAt (r i) := by
  simp only [denOK,force_eq,Bool.and_eq_true] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e : Replay.form (balls word) (terms (row i)) = ballAt (a i) := by
    rw [show balls word = fun i => ballAt (word i) from rfl,row_form hf h1,ballAt,slots,
      Nat.eq_of_beq_eq_true h2,Nat.eq_of_beq_eq_true h3,Nat.eq_of_beq_eq_true h4]
  rw [e]
  exact (inverse_eq h5).1

theorem inverses_ok {inputs : Inputs} {ps : Array Power} {c : Chain} {row a r : ℕ → ℕ}
    {t : ℕ → Steps} {k : ℕ} (chain : c.evaluate ⟨1,10⟩ inputs.read = vec m (pick k (balls word) out))
    (hf : ∀ i, Fits (named m k out word i))
    (h : Holds (denOK (named m k out word) row a r t) 0 n) :
    (values ⟨1,10⟩ inputs ⟨ps,vec n (fun i => terms (row i))⟩ c).map (Ball.inverse ⟨1,10⟩) =
      vec n (balls r) := by
  refine via_inv (forms_eq (p := ps) (l := fun i => terms (row i)) chain) ?_
  apply Holds.every
  intro i u v
  change sameBall (Ball.inverse _ _) (ballAt (r i)) = true
  rw [den_eq hf (h i u v)]
  simp [sameBall]

theorem coefficients_ok {inputs : Inputs} {c : Compiled} {ps : Array Power} {row inv cEdge cOut cWord
    coeff : ℕ → ℕ} {k d q : ℕ}
    (shape : c.numerators = ⟨ps,vec n (fun i => terms (row i))⟩)
    (chain : c.powers.evaluate ⟨1,10⟩ inputs.read = vec m (pick k (balls word) out))
    (hf : ∀ i, Fits (named m k out word i))
    (den : (values ⟨1,10⟩ inputs c.denom c.denomPowers).map (Ball.inverse ⟨1,10⟩) = vec d (balls inv))
    (divs : c.divisors = stage q (fun i => pair (cEdge i)) n cOut)
    (head : Nat.beq (cWord 0) oneWord = true)
    (nodes : Holds (nodeOK (clip d inv) cEdge cWord) 0 q)
    (h : Holds (coeffOK (named m k out word) row (picked q cWord cOut) coeff) 0 n) :
    coefficients ⟨1,10⟩ inputs c = vec n (balls coeff) := by
  refine via_coefficients (by rw [shape]; exact forms_eq (l := fun i => terms (row i)) chain) den
    (by rw [divs,clip_get]; exact stage_ok head nodes n cOut) ?_
  rw [picked_eq]
  exact coeffs_every hf h

/-! Factor lists as numerals. -/

def numeral (b : ℕ) (l : List ℕ) : ℕ := l.foldr (fun a n => Nat.add (Nat.succ a) (Nat.mul b n)) 0

def decode (b : ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,n => if n = 0 then [] else (n%b-1)::decode b k (n/b)

theorem decode_fuel {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    ∀ k, n ≤ k → decode b k n = decode b n n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    cases n with
    | zero => cases k <;> simp [decode]
    | succ n =>
      obtain ⟨k,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      have q : (n+1)/b < n+1 := Nat.div_lt_self (by omega) (by omega)
      rw [decode,decode,ite_eq_right (by omega),ite_eq_right (by omega),ih _ q k (by omega),
        ih _ q n (by omega)]

def listOf (b n : ℕ) : List ℕ := decode b n n

theorem listOf_zero (b : ℕ) : listOf b 0 = [] := rfl

theorem listOf_cons {b a n : ℕ} (ha : a+1 < b) : listOf b (a+1+b*n) = a :: listOf b n := by
  have q : (a+1+b*n)/b = n := by
    rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt ha,zero_add]
  have r : (a+1+b*n)%b = a+1 := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  have le : n ≤ a+b*n := (Nat.le_mul_of_pos_left n (by omega)).trans (Nat.le_add_left _ _)
  rw [listOf,show a+1+b*n = (a+b*n)+1 by ring,decode,ite_eq_right (by omega),
    show (a+b*n)+1 = a+1+b*n by ring,q,r,decode_fuel (by omega) n _ le]
  rfl

theorem listOf_numeral {b : ℕ} {l : List ℕ} (h : ∀ a ∈ l, a+1 < b) : listOf b (numeral b l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change listOf b (a+1+b*numeral b l) = _
    rw [listOf_cons (h a List.mem_cons_self),ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

def linkOK (b : ℕ) (edge code : ℕ → ℕ) (i : ℕ) : Bool :=
  force (fun e => and (Nat.ble (Nat.shiftRight e 16) i) <|
    and (Nat.ble (Nat.add (Nat.mod e 65536) 2) b) <|
    Nat.beq (code (Nat.succ i)) (Nat.add (Nat.succ (Nat.mod e 65536))
      (Nat.mul b (code (Nat.shiftRight e 16))))) (edge i)

theorem links_ok {b : ℕ} {code : ℕ → ℕ} (h : Holds (linkOK b edge code) 0 n) :
    every (link (fun i => pair (edge i)) (fun i => listOf b (code i))) 0 n = true := by
  apply Holds.every
  intro i u v
  have e := h i u v
  simp only [linkOK,force_eq,Bool.and_eq_true] at e
  obtain ⟨e1,e2,e3⟩ := e
  have e1 : (pair (edge i)).2 < i+1 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true e1)
  have e2 : (pair (edge i)).1+2 ≤ b := Nat.le_of_ble_eq_true e2
  have e3 : code (i+1) = (pair (edge i)).1+1+b*code (pair (edge i)).2 := Nat.eq_of_beq_eq_true e3
  refine decide_eq_true ?_
  rw [Replay.get,ite_eq_left e1]
  dsimp only
  rw [e3,listOf_cons (by omega)]

/-- The numeral of `k` equal entries followed by a list. -/
def repeated (a k t : ℕ) : ℕ :=
  force (fun p => Nat.add (Nat.mul (Nat.succ a) (Nat.div (Nat.sub p 1) 7)) (Nat.mul p t)) (Nat.pow 8 k)

theorem repeated_eq (a k : ℕ) (l : List ℕ) :
    numeral 8 (List.replicate k a ++ l) = repeated a k (numeral 8 l) := by
  rw [repeated,force_eq]
  change _ = (a+1)*((8^k-1)/7) + 8^k*numeral 8 l
  have g : ∀ k, 7*((8^k-1)/7)+1 = 8^k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ]; omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    change a+1+8*numeral 8 (List.replicate k a ++ l) = _
    rw [ih]
    have u := g k
    have v := g (k+1)
    rw [pow_succ] at v ⊢
    have w : (8^k*8-1)/7 = 8*((8^k-1)/7)+1 := by omega
    rw [w]
    ring

def factorCode (x : ℕ) : ℕ :=
  repeated 0 (Nat.mod x 256) <| repeated 1 (Nat.mod (Nat.shiftRight x 8) 256) <|
  repeated 2 (Nat.mod (Nat.shiftRight x 16) 256) <| repeated 3 (Nat.mod (Nat.shiftRight x 24) 256) <|
  repeated 4 (Nat.mod (Nat.shiftRight x 32) 256) <| repeated 5 (Nat.mod (Nat.shiftRight x 40) 256) <|
  repeated 6 (Nat.shiftRight x 48) 0

theorem factor_code (x : ℕ) : numeral 8 (Erdos1020.Dyad.factors (monomial x)) = factorCode x := by
  rw [Erdos1020.Dyad.factors]
  simp only [List.append_assoc]
  rw [repeated_eq,repeated_eq,repeated_eq,repeated_eq,repeated_eq,repeated_eq,
    ← List.append_nil (List.replicate _ 6),repeated_eq]
  rfl

theorem factor_small (p : Power) : ∀ a ∈ Erdos1020.Dyad.factors p, a+1 < 8 := by
  intro a h
  simp only [Erdos1020.Dyad.factors,List.mem_append,List.mem_replicate] at h
  omega

def outOK (n : ℕ) (code out pow : ℕ → ℕ) (i : ℕ) : Bool :=
  and (Nat.ble (out i) n) (Nat.beq (code (out i)) (factorCode (pow i)))

theorem powers_ok {code pow : ℕ → ℕ} (head : Nat.beq (code 0) 0 = true)
    (links : Holds (linkOK 8 edge code) 0 n) (outs : Holds (outOK n code out pow) 0 m) :
    (stage n (fun i => pair (edge i)) m out).run [] List.cons =
      (vec m (fun i => monomial (pow i))).map Erdos1020.Dyad.factors := by
  refine trace_powers (x := fun i => listOf 8 (code i))
    (by rw [Nat.eq_of_beq_eq_true head]; rfl) (links_ok links) ?_
  apply Holds.every
  intro i u v
  have e := outs i u v
  rw [outOK,Bool.and_eq_true] at e
  refine decide_eq_true ?_
  rw [Replay.get,ite_eq_left (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true e.1)),
    Nat.eq_of_beq_eq_true e.2,← factor_code,listOf_numeral (factor_small _)]

def listOK (n b : ℕ) (code out : ℕ → ℕ) (f : ℕ → List ℕ) (i : ℕ) : Bool :=
  and (Nat.ble (out i) n) <|
  and ((f i).all fun a => Nat.ble (Nat.add a 2) b) (Nat.beq (code (out i)) (numeral b (f i)))

theorem lists_ok {b : ℕ} {code : ℕ → ℕ} {f : ℕ → List ℕ} (head : Nat.beq (code 0) 0 = true)
    (links : Holds (linkOK b edge code) 0 n) (outs : Holds (listOK n b code out f) 0 m) :
    (stage n (fun i => pair (edge i)) m out).run [] List.cons = vec m f := by
  refine trace_eq (x := fun i => listOf b (code i))
    (by rw [Nat.eq_of_beq_eq_true head]; rfl) (links_ok links) ?_
  apply Holds.every
  intro i u v
  have e := outs i u v
  simp only [listOK,Bool.and_eq_true] at e
  refine decide_eq_true ?_
  rw [Replay.get,ite_eq_left (Nat.lt_succ_of_le (Nat.le_of_ble_eq_true e.1)),
    Nat.eq_of_beq_eq_true e.2.2,listOf_numeral]
  intro a ha
  have := Nat.le_of_ble_eq_true (List.all_eq_true.mp e.2.1 a ha)
  change a+2 ≤ b at this
  omega

/-! The products in the parameters of a strip, one factor at a time. -/

def varyOK (x : Ball) (r : ℕ) (w : ℕ → ℕ) (i : ℕ) : Bool :=
  sameBall (Make.mul ⟨1,10⟩ (ballAt (w i))
    (Make.one.sub (Ball.inverse ⟨1,10⟩ ((Ball.literal r).add (x.times i))))) (ballAt (w (i+1)))

def deltaOK (x : Ball) (r : ℕ) (w : ℕ → ℕ) (i : ℕ) : Bool :=
  sameBall ((ballAt (w i)).add (Make.mul ⟨1,10⟩
    (Make.one.add (Make.mul ⟨1,10⟩ (Make.mul ⟨1,10⟩ x x) (ballAt (w i))))
    (Make.div ⟨1,10⟩ (Ball.literal i) (Make.mul ⟨1,10⟩
      (((Ball.literal r).add (x.times i)).sub Make.one)
      (((Ball.literal r).add (x.times i)).sub (x.times r)))))) (ballAt (w (i+1)))

theorem row_ok {x : Ball} {r : ℕ} {d q : ℕ → ℕ} (d0 : sameBall Make.one (ballAt (d 0)) = true)
    (q0 : sameBall Make.zero (ballAt (q 0)) = true) (hd : Holds (varyOK x r d) 0 r)
    (hq : Holds (deltaOK x r q) 0 r) :
    Make.horizontal ⟨1,10⟩ x r = Make.pack ⟨1,10⟩ x (Make.reci r) (ballAt (d r))
      (Make.mul ⟨1,10⟩ (ballAt (d r)) (Make.one.add
        (Make.mul ⟨1,10⟩ (Make.mul ⟨1,10⟩ x x) (ballAt (q r)))))
      (Make.mul ⟨1,10⟩ (ballAt (d r)) (ballAt (q r))) := by
  have a : ∀ i, i ≤ r → Make.product ⟨1,10⟩ (fun i => Make.one.sub (Ball.inverse ⟨1,10⟩
      ((Ball.literal r).add (x.times i)))) i = ballAt (d i) := by
    intro i
    induction i with
    | zero => exact fun _ => ball_eq d0
    | succ i h =>
      intro l
      rw [Make.product,h (by omega)]
      exact ball_eq (hd i (Nat.zero_le i) l)
  have b : ∀ i, i ≤ r → Make.delta ⟨1,10⟩ x r i = ballAt (q i) := by
    intro i
    induction i with
    | zero => exact fun _ => ball_eq q0
    | succ i h =>
      intro l
      rw [Make.delta,h (by omega)]
      exact ball_eq (hq i (Nat.zero_le i) l)
  rw [Make.horizontal,Make.varying,a r le_rfl,b r le_rfl]

def otherOK (y : Ball) (k : ℕ) (w : ℕ → ℕ) (i : ℕ) : Bool :=
  sameBall (Make.mul ⟨1,10⟩ (ballAt (w i))
    (Make.one.sub (Ball.inverse ⟨1,10⟩ ((Ball.literal k).sub (y.times (i+1)))))) (ballAt (w (i+1)))

theorem other_ok {y : Ball} {k : ℕ} {w : ℕ → ℕ} (w0 : sameBall Make.one (ballAt (w 0)) = true)
    (h : Holds (otherOK y k w) 0 (k-1)) : Make.other ⟨1,10⟩ y k = ballAt (w (k-1)) := by
  have a : ∀ i, i ≤ k-1 → Make.product ⟨1,10⟩ (fun i => Make.one.sub (Ball.inverse ⟨1,10⟩
      ((Ball.literal k).sub (y.times (i+1))))) i = ballAt (w i) := by
    intro i
    induction i with
    | zero => exact fun _ => ball_eq w0
    | succ i g =>
      intro l
      rw [Make.product,g (by omega)]
      exact ball_eq (h i (Nat.zero_le i) l)
  exact a (k-1) le_rfl

#print axioms row_ok
#print axioms other_ok
end Erdos1020.Slice.SignWitness.Strip
end
