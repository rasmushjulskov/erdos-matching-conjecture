import Erdos1020General.SignWitnessStripProduct
import Erdos1020General.SignWitnessSeriesGram
import Erdos1020General.SignWitnessSeriesSplit
import Erdos1020General.SignWitnessDyadLiteral
import Erdos1020General.SignWitnessPack

/-! Packed values, tables and loops. One word stores an error below bit
200, a norm below bit 456, and 11 biased coefficients of width 224. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Strip
open Rect
open Erdos1020.Dyad Finset Replay

/-- Replace an index by its literal before using it. Kernel caches then
recognize repeated table entries. -/
def force {α : Type} (f : ℕ → α) (i : ℕ) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) i

theorem force_eq {α : Type} (f : ℕ → α) (i : ℕ) : force f i = f i := by cases i <;> rfl

/-- Leaf `i` of a binary tree. -/
def leafAt (t : Pack.Tree) (i : ℕ) : ℕ :=
  Pack.Tree.rec (motive := fun _ => ℕ → ℕ) (fun x _ => x)
    (fun k _ _ l r i => Bool.rec (motive := fun _ => ℕ) (r (Nat.sub i k)) (l i)
      (Nat.ble (Nat.succ i) k)) t i

/-- Entry `i` of a table with `size` words of equal width in each leaf. The
kernel keeps every leaf it has reached, so repeated access skips the tree. -/
def fetch (size bits : ℕ) (t : Pack.Tree) (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (force (leafAt t) (Nat.div i size)) (Nat.mul (Nat.mod i size) bits))
    (Nat.pow 2 bits)

/-- All entries in a range pass. -/
def loop (f : ℕ → Bool) (i n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k r => and (force f (Nat.add i k)) r) n

def Holds (f : ℕ → Bool) (i j : ℕ) : Prop := ∀ k, i ≤ k → k < j → f k = true

theorem loop_holds {f : ℕ → Bool} {i n : ℕ} (h : loop f i n = true) : Holds f i (i+n) := by
  induction n with
  | zero => intro k a b; omega
  | succ n ih =>
    have e := Bool.and_eq_true_iff.mp h
    intro k a b
    by_cases c : k = i+n
    · subst k; exact (force_eq f _).symm.trans e.1
    · exact ih e.2 k a (by omega)

theorem Holds.join {f : ℕ → Bool} {i j k : ℕ} (a : Holds f i j) (b : Holds f j k) :
    Holds f i k := fun m u v =>
  if h : m < j then a m u h else b m (by omega) v

theorem Holds.every {f : ℕ → Bool} {n : ℕ} (a : Holds f 0 n) : every f 0 n = true := by
  rw [Replay.every,List.all_eq_true]
  intro i hi
  exact a i (Nat.zero_le _) (by simpa [List.mem_range'_1] using hi)

def total (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k r => Nat.add (f k) r) n

theorem total_eq (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f n + total f n = _
    rw [ih,sum_range_succ,add_comm]

def coords (w : ℕ) : ℕ := Nat.shiftRight w 456
def slots (w : ℕ) : ℕ := moves valueSteps (coords w)
def normOf (w : ℕ) : ℕ := Nat.mod (Nat.shiftRight w 200) (2^256)
def errOf (w : ℕ) : ℕ := Nat.mod w (2^200)

def ballAt (w : ℕ) : Ball := biased valueBias (slots w) (normOf w) (errOf w)

def coord (u k : ℕ) : ℤ := (lane 224 u k:ℤ) - (2^223:ℕ)

/-- The structural bounds needed for linear operations on short lanes. -/
structure Fits (w : ℕ) : Prop where
  size : w < 2^2920
  err : errOf w < 2^160
  norm : normOf w < 2^216
  digits : ∀ k < 11, (coord (coords w) k).natAbs ≤ normOf w

/-- Slots of a short coordinate vector, in the exact frozen order. -/
def unfold6 (d : ℕ → ℤ) : ℤ := wide (fun i => if sel 10 i then d (rank 10 i) else 0) 21

theorem slots_eq {u : ℕ} (h : u < 2^2464) :
    ((moves valueSteps u:ℕ):ℤ) - (valueBias:ℤ) = unfold6 (coord u) := by
  rw [valueShape.moves 21 (by omega) (fun i => past_six) h,lanes_wide,valueBias_eq,lanes_wide,
    ← wide_sub,unfold6]
  congr 1
  funext i
  split
  · rfl
  · rfl

def fitOK (w : ℕ) : Bool :=
  let u := coords w
  let a := spanOf valueTop u (above 224 valueTop u)
  and (Nat.beq (Nat.shiftRight w 2920) 0) <|
  and (Nat.beq (Nat.shiftRight (errOf w) 160) 0) <|
  and (Nat.beq (Nat.shiftRight (normOf w) 216) 0) <|
  and (Nat.beq (Nat.land a valueHigh) 0) <|
  Nat.ble (Nat.mod a (2^224-1)) (normOf w)

theorem shift_lt {x k : ℕ} (h : Nat.beq (Nat.shiftRight x k) 0 = true) : x < 2^k := by
  have e : x >>> k = 0 := Nat.eq_of_beq_eq_true h
  rw [Nat.shiftRight_eq_div_pow] at e
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp e

/-- Bounded digits in short lanes, from the same masks as in wide slots. -/
theorem short_small {w n : ℕ} {a : ℕ → ℕ} (hw : 8 ≤ w) (ha : ∀ i < n, a i < 2^w)
    (h : lanes w a n &&& lanes w (fun _ => 2^w-2^(w-8)) n = 0) :
    ∀ i < n, a i < 2^(w-8) := by
  intro i hi
  have pos := Nat.two_pow_pos (w-8)
  have le : 2^(w-8) ≤ 2^w := Nat.pow_le_pow_right (by omega) (by omega)
  rw [lanes_and ha (fun i _ => by omega)] at h
  have z := (sum_eq_zero_iff.mp h) i (mem_range.mpr hi)
  have y : a i &&& (2^w-2^(w-8)) = 0 := by
    rcases Nat.mul_eq_zero.mp z with y | y
    · exact y
    · exact absurd y (Nat.two_pow_pos _).ne'
  have e := and_mask (u := a i) (k := w-8) (a := 8) (by
    rw [show w-8+8 = w by omega]; exact ha i hi)
  rw [show w-8+8 = w by omega,y] at e
  have := Nat.mod_lt (a i) pos
  omega

theorem short_sum {v n u top high : ℕ} (hv : 7 ≤ v) (hn : n ≤ 128)
    (ht : top = lanes (v+1) (fun _ => 2^v) n)
    (hh : high = lanes (v+1) (fun _ => 2^(v+1)-2^(v+1-8)) n) (hu : u < 2^((v+1)*n))
    (ok : Nat.beq (Nat.land (spanOf top u (above (v+1) top u)) high) 0 = true) :
    Nat.mod (spanOf top u (above (v+1) top u)) (2^(v+1)-1) =
      ∑ k ∈ range n, ((lane (v+1) u k:ℤ) - 2^v).natAbs ∧
    ∑ k ∈ range n, ((lane (v+1) u k:ℤ) - 2^v).natAbs < 2^v := by
  have p := above_lanes (w := v) (n := n) (U := u) hu
  have s := span_lanes (w := v) (n := n) (U := u) hu
  rw [← ht] at p s
  rw [← p] at s
  have z : spanOf top u (above (v+1) top u) &&& high = 0 := Nat.eq_of_beq_eq_true ok
  have pow : 2^(v+1) = 2^v+2^v := by rw [pow_succ]; omega
  have lt (k : ℕ) : ((lane (v+1) u k:ℤ) - 2^v).natAbs < 2^(v+1) := by
    have := lane_lt (v+1) u k
    have : ((2^v:ℕ):ℤ) = 2^v := by push_cast; rfl
    have := Nat.two_pow_pos v
    omega
  rw [s,hh] at z
  have d := short_small (by omega) (fun i _ => lt i) z
  have t : ∑ k ∈ range n, ((lane (v+1) u k:ℤ) - 2^v).natAbs < 2^v := by
    have a : ∑ k ∈ range n, ((lane (v+1) u k:ℤ) - 2^v).natAbs ≤
        ∑ _k ∈ range n, (2^(v+1-8)-1) :=
      sum_le_sum fun i hi => by have := d i (mem_range.mp hi); omega
    rw [sum_const,card_range,smul_eq_mul] at a
    have b := Nat.mul_le_mul_right (2^(v+1-8)-1) hn
    have c : 128*2^(v+1-8) = 2^v := by
      rw [show 128 = 2^7 from rfl,← pow_add]; congr 1; omega
    have := Nat.two_pow_pos (v+1-8)
    omega
  refine ⟨?_,t⟩
  rw [s]
  exact lanes_sum (by have := Nat.two_pow_pos v; omega)

theorem fits_of {w : ℕ} (h : fitOK w = true) : Fits w := by
  simp only [fitOK,Bool.and_eq_true] at h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have a := shift_lt h1
  have b : coords w < 2^((223+1)*11) := by
    change w >>> 456 < _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact a)
  have s := (short_sum (by omega) (by omega) valueTop_eq valueHigh_eq b h4).1
  refine ⟨a,shift_lt h2,shift_lt h3,fun k hk => ?_⟩
  have t := Nat.le_of_ble_eq_true h5
  rw [s] at t
  refine le_trans ?_ t
  exact single_le_sum (f := fun k => ((lane (223+1) (coords w) k:ℤ) - 2^223).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hk)

/-! Product nodes. -/

def multiply (x y z : ℕ) : Bool :=
  productOK (slots x) (normOf x) (errOf x) (slots y) (normOf y) (errOf y)
    (slots z) (normOf z) (errOf z)

theorem multiply_eq {x y z : ℕ} (h : multiply x y z = true) :
    Ball.product ⟨1,10⟩ (ballAt x) (ballAt y) = ballAt z := product_eq h

/-- One recurrence step and the shape bounds of its result. -/
def nodeOK (args : ℕ → ℕ) (edge : ℕ → ℕ) (v : ℕ → ℕ) (i : ℕ) : Bool :=
  let e := edge i
  and (Nat.ble (Nat.shiftRight e 16) i) <|
  and (fitOK (v (Nat.succ i))) <|
  multiply (force args (Nat.mod e 65536)) (force v (Nat.shiftRight e 16)) (v (Nat.succ i))

variable {args edge v : ℕ → ℕ} {i n m : ℕ}

theorem node_trial (h : nodeOK args edge v i = true) :
    trial ⟨1,10⟩ (fun j => ballAt (args j)) (fun j => pair (edge j)) (fun j => ballAt (v j)) i =
      true := by
  simp only [nodeOK,Bool.and_eq_true,force_eq] at h
  obtain ⟨a,_,b⟩ := h
  have e := multiply_eq b
  have lt : (pair (edge i)).2 < i+1 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true a)
  have q : step ⟨1,10⟩ (fun j => ballAt (args j)) (fun j => pair (edge j))
      (fun j => ballAt (v j)) i = ballAt (v (i+1)) := by
    rw [step,Replay.get,ite_eq_left lt]
    exact e
  rw [trial,checkBall,q]
  simp [sameBall]

theorem nodes_trial (h : Holds (nodeOK args edge v) 0 n) :
    every (trial ⟨1,10⟩ (fun j => ballAt (args j)) (fun j => pair (edge j))
      (fun j => ballAt (v j))) 0 n = true :=
  Holds.every fun k a b => node_trial (h k a b)

theorem nodes_fit (one : fitOK (v 0) = true) (h : Holds (nodeOK args edge v) 0 n) :
    ∀ i < n+1, Fits (v i) := by
  intro i hi
  cases i with
  | zero => exact fits_of one
  | succ i =>
    have a := h i (Nat.zero_le _) (by omega)
    simp only [nodeOK,Bool.and_eq_true] at a
    exact fits_of a.2.1

end Erdos1020.Slice.SignWitness.Strip
end
