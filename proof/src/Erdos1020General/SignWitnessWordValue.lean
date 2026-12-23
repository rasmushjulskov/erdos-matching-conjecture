import Erdos1020General.SignWitnessWordTable

/-! Values on the point grid. One word holds the error below bit 256 and
the value above it. All stored factors are positive, so their norm is the
value itself. Numerators are signed and never stored: their positive and
negative parts are two lanes of a single sum. -/

set_option exponentiation.threshold 2000

noncomputable section
namespace Erdos1020.Slice.SignWitness.Word
open Erdos1020.Dyad Finset Replay

def low (w : ℕ) : ℕ := Nat.mod w (2^256)
def high (w : ℕ) : ℕ := Nat.shiftRight w 256

/-- A positive value. -/
def ballAt (w : ℕ) : Ball := ⟨⟨(high w:ℤ),high w⟩,low w,true⟩
def balls (v : ℕ → ℕ) : Values := fun i => ballAt (v i)

theorem low_eq (w : ℕ) : low w = w % 2^256 := rfl
theorem high_eq (w : ℕ) : high w = w/2^256 := Nat.shiftRight_eq_div_pow w _

def oneWord : ℕ := Nat.mul (2^192) (2^256)
theorem one_ball : ballAt oneWord = Ball.literal 1 := ball_eq (by decide +kernel)

structure Fits (w : ℕ) : Prop where
  err : low w < 2^190
  value : high w < 2^255

theorem one_fit : Fits oneWord := ⟨by decide +kernel,by decide +kernel⟩

theorem get_balls (n : ℕ) (v : ℕ → ℕ) :
    Replay.get n (balls v) (Ball.literal 1) = balls (clip n oneWord v) :=
  clip_get n oneWord v ballAt _ one_ball

theorem half_pow : half = 2^447 := rfl
theorem unit_pow : unit = 2^192 := rfl

theorem read_scalar (z : ℤ) (b : ℕ) :
    Packed.read 1 0 ⟨z,b⟩ = if z = 0 then [] else [(0,z)] := by
  simp [Packed.read,chunks]

theorem size_scalar (z : ℤ) (b : ℕ) : size (Packed.read 1 0 ⟨z,b⟩) = z.natAbs := by
  rw [read_scalar]
  split
  · rename_i h; simp [h,size]
  · simp [size]

/-- The frozen product of two exact integers with their norms and errors. -/
theorem product_scalar {za zb : ℤ} {ba bb ea eb : ℕ} (h : ba*bb < 2^447) :
    Ball.product ⟨1,0⟩ ⟨⟨za,ba⟩,ea,true⟩ ⟨⟨zb,bb⟩,eb,true⟩ =
      ⟨⟨(za*zb) >>> 192,((za*zb) >>> 192).natAbs⟩,
        ceiling (ea*(bb+eb)+ba*eb+(za*zb-((za*zb) >>> 192) <<< 192).natAbs) unit,true⟩ := by
  have s : (Packed.mul ⟨za,ba⟩ ⟨zb,bb⟩).safe = true := decide_eq_true h
  have r : Packed.read 1 (0+0) (Packed.mul ⟨za,ba⟩ ⟨zb,bb⟩) =
      if za*zb = 0 then [] else [(0,za*zb)] := read_scalar _ _
  rw [Ball.product]
  dsimp only
  rw [ite_eq_left (by rw [s]; rfl),r]
  by_cases e : za*zb = 0
  · rw [ite_eq_left e,e]
    simp [Dyad.cut,Packed.fromDigits,code,size]
  · rw [ite_eq_right e]
    simp [Dyad.cut,degree,Packed.fromDigits,code,size,precision]

theorem shift_nat (n : ℕ) : ((n:ℤ) >>> 192) = ((n/2^192:ℕ):ℤ) := by
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  rfl

theorem left_nat (n : ℤ) : n <<< 192 = n*2^192 := by
  rw [Int.shiftLeft_eq]

def paid (loss : ℕ) : ℕ := Nat.shiftRight (Nat.add loss (2^192-1)) 192

theorem paid_eq (loss : ℕ) : paid loss = ceiling loss unit := by
  change (loss + (2^192-1)) >>> 192 = (loss+2^192-1)/2^192
  rw [Nat.shiftRight_eq_div_pow,Nat.add_sub_assoc (Nat.one_le_two_pow)]

/-- Product of two positive words. -/
def nodeCheck (x y w : ℕ) : Bool :=
  force (fun p =>
    and (Nat.beq (Nat.shiftRight p 447) 0) <|
    and (Nat.beq (high w) (Nat.shiftRight p 192)) <|
    and (Nat.beq (low w) (paid (Nat.add (Nat.add (Nat.mul (low x) (Nat.add (high y) (low y)))
      (Nat.mul (high x) (low y))) (Nat.mod p (2^192)))))
    (Nat.beq (Nat.shiftRight (low w) 190) 0)) (Nat.mul (high x) (high y))

theorem node_eq {x y w : ℕ} (h : nodeCheck x y w = true) :
    Ball.product ⟨1,0⟩ (ballAt x) (ballAt y) = ballAt w ∧ Fits w := by
  simp only [nodeCheck,force_eq,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d⟩ := h
  have a : high x*high y < 2^447 := shift_lt a
  have b : high w = high x*high y/2^192 := by
    rw [Nat.eq_of_beq_eq_true b]; exact Nat.shiftRight_eq_div_pow _ _
  have c := Nat.eq_of_beq_eq_true c
  rw [paid_eq] at c
  refine ⟨?_,shift_lt d,?_⟩
  · rw [ballAt,ballAt,product_scalar a,ballAt,← Nat.cast_mul,shift_nat,left_nat]
    have r : (((high x*high y:ℕ):ℤ) - ((high x*high y/2^192:ℕ):ℤ)*2^192).natAbs =
        high x*high y%2^192 := by
      have := Nat.div_add_mod (high x*high y) (2^192)
      omega
    rw [r,c,b,Int.natAbs_natCast]
    rfl
  · rw [b]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact a)

/-! Chains of products. -/

def nodeOK (args edge word : ℕ → ℕ) (i : ℕ) : Bool :=
  force (fun e => nodeCheck (force args (Nat.mod e 65536))
    (force (clip (Nat.succ i) oneWord word) (Nat.shiftRight e 16)) (word (Nat.succ i))) (edge i)

variable {args edge word out : ℕ → ℕ} {n m : ℕ}

theorem node_step {i : ℕ} (h : nodeOK args edge word i = true) :
    trial ⟨1,0⟩ (balls args) (fun i => pair (edge i)) (balls word) i = true ∧
      Fits (word (i+1)) := by
  simp only [nodeOK,force_eq] at h
  obtain ⟨a,b⟩ := node_eq h
  refine ⟨?_,b⟩
  rw [trial,checkBall,step,get_balls]
  change sameBall (Ball.product _ (ballAt (args (edge i%65536)))
    (ballAt (clip (i+1) oneWord word (edge i >>> 16)))) (ballAt (word (i+1))) = true
  have a : Ball.product ⟨1,0⟩ (ballAt (args (edge i%65536)))
    (ballAt (clip (i+1) oneWord word (edge i >>> 16))) = ballAt (word (i+1)) := a
  rw [a]
  simp [sameBall]

/-- Words selected by the outputs of a chain. -/
def picked (n : ℕ) (word out : ℕ → ℕ) (i : ℕ) : ℕ := clip (Nat.succ n) oneWord word (out i)

theorem picked_eq (n : ℕ) (word out : ℕ → ℕ) :
    pick n (balls word) out = balls (picked n word out) := by
  funext i
  exact congrFun (get_balls (n+1) word) (out i)

theorem stage_ok (head : Nat.beq (word 0) oneWord = true)
    (h : Holds (nodeOK args edge word) 0 n) (m : ℕ) (out : ℕ → ℕ) :
    (stage n (fun i => pair (edge i)) m out).evaluate ⟨1,0⟩ (balls args) =
      vec m (balls (picked n word out)) := by
  rw [← picked_eq]
  exact stage_eq (v := balls word) (by rw [balls,Nat.eq_of_beq_eq_true head,one_ball])
    (Holds.every fun i a b => (node_step (h i a b)).1) m out

theorem stage_fit (head : Nat.beq (word 0) oneWord = true)
    (h : Holds (nodeOK args edge word) 0 n) (out : ℕ → ℕ) (i : ℕ) :
    Fits (picked n word out i) := by
  refine clip_all (fun i q => ?_) one_fit (out i)
  cases i with
  | zero => rw [Nat.eq_of_beq_eq_true head]; exact one_fit
  | succ i => exact (node_step (h i (Nat.zero_le _) (by omega))).2

/-! Parameters. -/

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

#print axioms product_scalar
#print axioms stage_ok
#print axioms stage_fit
#print axioms read_inputs
end Erdos1020.Slice.SignWitness.Word
end
