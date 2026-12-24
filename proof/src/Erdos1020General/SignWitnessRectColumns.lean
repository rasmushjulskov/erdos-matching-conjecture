import Erdos1020General.SignWitnessRectGram
import Erdos1020General.SignWitnessRectInverse
import Erdos1020General.SignWitnessSeriesFinal

/-! Residual columns and their charges. A column is one natural number
in slots of the frozen grid, biased by half the radix in every slot. Its
digit sum is charged directly, so columns need no literal of their own. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Rect
open Erdos1020.Dyad Finset Replay
open Erdos1020.Symbolic (Bunch)

/-! Norms of the Gram weights after cancellation. -/

def weightCoords (w : ℕ) : ℕ := Nat.shiftRight w 200
def weightSpan (w : ℕ) : ℕ :=
  spanOf weightTop (weightCoords w) (above 128 weightTop (weightCoords w))
def weightMass (w : ℕ) : ℕ := Nat.mod (weightSpan w) (2^128-1)
def weightFit (w : ℕ) : Bool :=
  and (Nat.beq (Nat.shiftRight w 5960) 0) (Nat.beq (Nat.land (weightSpan w) weightHigh) 0)

def weightDigit (w i : ℕ) : ℤ :=
  if sel 8 i then (lane 128 (weightCoords w) (rank 8 i):ℤ) - (2^127:ℕ) else 0

variable {w : ℕ}

theorem weight_lt (h : weightFit w = true) : weightCoords w < 2^(128*45) := by
  rw [weightFit,Bool.and_eq_true] at h
  change w >>> 200 < _
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact shift_lt h.1)

theorem weight_sum (h : weightFit w = true) :
    weightMass w = ∑ k ∈ range 45, ((lane 128 (weightCoords w) k:ℤ) - (2^127:ℕ)).natAbs ∧
    ∑ k ∈ range 45, ((lane 128 (weightCoords w) k:ℤ) - (2^127:ℕ)).natAbs < 2^127 := by
  have h' := h
  rw [weightFit,Bool.and_eq_true] at h'
  have s := short_sum (v := 127) (n := 45) (by omega) (by omega) weightTop_eq weightHigh_eq
    (weight_lt h) h'.2
  have c (k : ℕ) : ((lane 128 (weightCoords w) k:ℤ) - 2^127).natAbs =
      ((lane 128 (weightCoords w) k:ℤ) - (2^127:ℕ)).natAbs := by push_cast; rfl
  simp only [show 127+1 = 128 from rfl,c] at s
  exact s

theorem weight_small (h : weightFit w = true) (i : ℕ) : (weightDigit w i).natAbs < half := by
  rw [weightDigit,half_pow]
  split
  · rename_i s
    have g : i < 15*8+1 := by
      by_contra q; rw [past_eight (by omega)] at s; exact absurd s (by simp)
    have a := (weight_sum h).2
    have b := single_le_sum (f := fun k => ((lane 128 (weightCoords w) k:ℤ) - (2^127:ℕ)).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (weightShape.outside i g s).1)
    exact (b.trans_lt a).trans (Nat.pow_lt_pow_right (by omega) (by omega))
  · exact Nat.two_pow_pos _

theorem weight_wide (h : weightFit w = true) :
    (weightSlots w:ℤ) - (weightBias:ℤ) = wide (weightDigit w) 121 := by
  have e : (weightSlots w:ℤ) - (weightBias:ℤ) = wide (weightDigit w) 211 := by
    change ((moves weightSteps (weightCoords w):ℕ):ℤ) - _ = _
    rw [weightShape.moves 211 (by omega) (fun i => past_eight) (weight_lt h),lanes_wide,
      weightBias_eq,lanes_wide,← wide_sub]
    congr 1
    funext i
    rw [weightDigit]
    split <;> rfl
  rw [e,wide,wide,show 211 = 121+90 from rfl,sum_range_add]
  refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
  rw [weightDigit,past_eight (by omega)]
  simp

theorem weight_norm (h : weightFit w = true) :
    (Mass.weigh 15 8 ⟨(weightSlots w:ℤ)-(weightBias:ℤ),weightNorm w⟩).bound = weightMass w := by
  have safe : (Packed.mk ((weightSlots w:ℤ)-(weightBias:ℤ)) (weightNorm w)).safe = true := by
    refine decide_eq_true ?_
    rw [half_pow]
    exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (Nat.pow_lt_pow_right (by omega) (by omega))
  have r : Packed.read 15 8 ⟨(weightSlots w:ℤ)-(weightBias:ℤ),weightNorm w⟩ =
      chunks ((weightSlots w:ℤ)-(weightBias:ℤ)) 0 121 8 := rfl
  rw [Mass.weigh]
  dsimp only
  rw [ite_eq_left safe,r,weight_wide h,chunks_eq (fun i _ => weight_small h i) 8,size_canon,(weight_sum h).1]
  have a := weightShape.sum 121 (by omega) (fun i => past_eight)
    (fun k _ => ((lane 128 (weightCoords w) k:ℤ) - (2^127:ℕ)).natAbs)
  rw [a]
  refine sum_congr rfl fun i _ => ?_
  rw [weightDigit]
  split <;> rfl

theorem norms_ok {gram : ℕ → ℕ} {n : ℕ} (h : Holds (fun i => weightFit (gram i)) 0 n) :
    every (Series.normOK 15 8 (weightAt gram) (fun i => weightMass (gram i))) 0 n = true :=
  Holds.every fun i a b => decide_eq_true (weight_norm (h i a b))

/-! Tables extended by zero. -/

def zeroGram : ℕ := Nat.shiftLeft weightTop 200
def zeroWord : ℕ := Nat.shiftLeft valueTop 456

def clipGram (n : ℕ) (gram : ℕ → ℕ) (i : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) zeroGram (gram i) (Nat.ble (Nat.succ i) n)
def clipWord (n : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) zeroWord (c i) (Nat.ble (Nat.succ i) n)

def massAt (w : ℕ) : Mass := ⟨⟨(weightSlots w:ℤ)-(weightBias:ℤ),weightNorm w⟩,weightMass w⟩

theorem mass_get (n : ℕ) (gram : ℕ → ℕ) :
    Replay.get n (Series.masses (weightAt gram) (fun i => weightMass (gram i))) Mass.zero =
      fun i => massAt (clipGram n gram i) := by
  have z : massAt zeroGram = Mass.zero := by
    have a : weightSlots zeroGram = weightBias := Nat.eq_of_beq_eq_true (by decide +kernel)
    have b : weightNorm zeroGram = 0 := Nat.eq_of_beq_eq_true (by decide +kernel)
    have c : weightMass zeroGram = 0 := Nat.eq_of_beq_eq_true (by decide +kernel)
    rw [massAt,a,b,c,sub_self]
    rfl
  funext i
  by_cases h : i < n
  · rw [Replay.get,ite_eq_left h,clipGram,
      show Nat.ble (Nat.succ i) n = true from Nat.ble_eq_true_of_le h]
    rfl
  · have e : Nat.ble (Nat.succ i) n = false := by
      rw [Bool.eq_false_iff]; exact fun q => h (Nat.le_of_ble_eq_true q)
    rw [Replay.get,ite_eq_right h,clipGram,e]
    exact z.symm

theorem word_get (n : ℕ) (c : ℕ → ℕ) :
    Replay.get n (balls c) (Ball.literal 0) = fun i => ballAt (clipWord n c i) := by
  have z : ballAt zeroWord = Ball.literal 0 := ball_eq (by decide +kernel)
  funext i
  by_cases h : i < n
  · rw [Replay.get,ite_eq_left h,clipWord,
      show Nat.ble (Nat.succ i) n = true from Nat.ble_eq_true_of_le h]
    rfl
  · have e : Nat.ble (Nat.succ i) n = false := by
      rw [Bool.eq_false_iff]; exact fun q => h (Nat.le_of_ble_eq_true q)
    rw [Replay.get,ite_eq_right h,clipWord,e]
    exact z.symm

/-! Bunches of rows with a common coefficient. -/

structure Tables where
  weights : ℕ
  gram : ℕ → ℕ
  values : ℕ
  coeff : ℕ → ℕ
  rows : ℕ → ℕ
  items : ℕ → ℕ

namespace Tables
variable (T : Tables)

def width (t : ℕ) : ℕ := Nat.mod (T.items t) 65536
def row (t q : ℕ) : ℕ := T.rows (Nat.add (Nat.shiftRight (T.items t) 32) q)
def value (t : ℕ) : ℕ := clipWord T.values T.coeff (Nat.mod (Nat.shiftRight (T.items t) 16) 65536)
def gramSlots (j : ℕ) : ℕ := weightSlots (clipGram T.weights T.gram j)
def gramNorm (j : ℕ) : ℕ := weightNorm (clipGram T.weights T.gram j)
def gramMass (j : ℕ) : ℕ := weightMass (clipGram T.weights T.gram j)

/-- Sums over the rows of one bunch. -/
def slotSum (t : ℕ) : ℕ := total (fun q => force T.gramSlots (T.row t q)) (T.width t)
def normSum (t : ℕ) : ℕ := total (fun q => force T.gramNorm (T.row t q)) (T.width t)
def massSum (t : ℕ) : ℕ := total (fun q => force T.gramMass (T.row t q)) (T.width t)

def valueSlots (i : ℕ) : ℕ := slots (clipWord T.values T.coeff i)
def slotsOf (t : ℕ) : ℕ := force T.valueSlots (Nat.mod (Nat.shiftRight (T.items t) 16) 65536)

/-- Unsigned sums over the bunches `x>>>16, …` of one column. -/
def first (x q : ℕ) : ℕ := Nat.add (Nat.shiftRight x 16) q
def size (x : ℕ) : ℕ := Nat.mod x 65536

def upper (x : ℕ) : ℕ :=
  Nat.add (Nat.add (total (fun q => Nat.mul (force T.slotSum (first x q)) (force T.slotsOf (first x q))) (size x))
    (Nat.mul (total (fun q => force T.width (first x q)) (size x)) columnBias)) longTop
def lower (x : ℕ) : ℕ :=
  Nat.add (Nat.mul valueBias (total (fun q => force T.slotSum (first x q)) (size x)))
    (Nat.mul weightBias (total (fun q => Nat.mul (force T.width (first x q))
      (force T.slotsOf (first x q))) (size x)))

def column (x : ℕ) : ℕ := Nat.sub (T.upper x) (T.lower x)
def columnNorm (x : ℕ) : ℕ :=
  total (fun q => Nat.mul (force T.normSum (first x q)) (normOf (force T.value (first x q)))) (size x)
def columnErr (x : ℕ) : ℕ :=
  total (fun q => Nat.mul (force T.massSum (first x q)) (errOf (force T.value (first x q)))) (size x)

/-- The frozen bunch list of a column. -/
def bunches (x : ℕ) : List Bunch := Replay.block (fun t => Replay.bunch T.rows (T.items t)) x

def exact (x : ℕ) : Ball :=
  gather (Replay.get T.weights (Series.masses (weightAt T.gram) (fun i => weightMass (T.gram i))) Mass.zero)
    (Replay.get T.values (balls T.coeff) (Ball.literal 0)) (T.bunches x)

theorem mass_sum (u : ℕ → ℕ) (n s : ℕ) :
    mass (fun i => massAt (u i)) (part s n T.rows) =
      ⟨⟨((∑ q ∈ range n, weightSlots (u (T.rows (s+q))):ℕ):ℤ) - n*(weightBias:ℤ),
        ∑ q ∈ range n, weightNorm (u (T.rows (s+q)))⟩,
        ∑ q ∈ range n, weightMass (u (T.rows (s+q)))⟩ := by
  rw [part,List.range'_eq_map_range,List.map_map,mass,List.foldr_map]
  have e : ∀ l : List ℕ, l.foldr (fun q a => (massAt (u ((T.rows ∘ fun x => s+x) q))).add a) Mass.zero =
      ⟨⟨(((l.map fun q => weightSlots (u (T.rows (s+q)))).sum:ℕ):ℤ) - l.length*(weightBias:ℤ),
        (l.map fun q => weightNorm (u (T.rows (s+q)))).sum⟩,
        (l.map fun q => weightMass (u (T.rows (s+q)))).sum⟩ := by
    intro l
    induction l with
    | nil => simp [Mass.zero,Packed.zero]
    | cons a l ih =>
      rw [List.foldr_cons,ih,Mass.add,Packed.add,Mass.mk.injEq,Packed.mk.injEq]
      refine ⟨⟨?_,rfl⟩,rfl⟩
      simp only [massAt,Function.comp_apply,List.map_cons,List.sum_cons,List.length_cons]
      push_cast
      ring
  rw [e]
  simp only [list_sum,List.length_range]

theorem bunch_term (t : ℕ) :
    (mass (Replay.get T.weights (Series.masses (weightAt T.gram)
      (fun i => weightMass (T.gram i))) Mass.zero) (Replay.bunch T.rows (T.items t)).rows).times
      (Replay.get T.values (balls T.coeff) (Ball.literal 0) (Replay.bunch T.rows (T.items t)).id) =
    ⟨⟨((T.slotSum t:ℤ) - T.width t*(weightBias:ℤ))*((slots (T.value t):ℤ)-(valueBias:ℤ)),
      T.normSum t*normOf (T.value t)⟩,T.massSum t*errOf (T.value t),true⟩ := by
  rw [mass_get,word_get,Replay.bunch]
  dsimp only
  rw [T.mass_sum]
  simp only [slotSum,normSum,massSum,total_eq,force_eq]
  rfl

theorem zero_ball : Ball.literal 0 = ⟨⟨0,0⟩,0,true⟩ := ball_eq (by decide +kernel)

theorem plain_upper (a b k j : ℕ) : Nat.add (Nat.add a (Nat.mul b k)) j = a+b*k+j := rfl
theorem plain_lower (a b k j : ℕ) : Nat.add (Nat.mul k a) (Nat.mul j b) = k*a+j*b := rfl

theorem upper_eq (x : ℕ) : T.upper x =
    (∑ q ∈ range (x%65536), T.slotSum ((x>>>16)+q)*slots (T.value ((x>>>16)+q))) +
      (∑ q ∈ range (x%65536), T.width ((x>>>16)+q))*columnBias + longTop := by
  have a : total (fun q => Nat.mul (force T.slotSum (first x q)) (force T.slotsOf (first x q))) (size x) =
      ∑ q ∈ range (x%65536), T.slotSum ((x>>>16)+q)*slots (T.value ((x>>>16)+q)) := by
    rw [total_eq]; simp only [force_eq,slotsOf]; rfl
  have b : total (fun q => force T.width (first x q)) (size x) =
      ∑ q ∈ range (x%65536), T.width ((x>>>16)+q) := by
    rw [total_eq]; simp only [force_eq]; rfl
  rw [upper,a,b]
  exact plain_upper _ _ _ _

theorem lower_eq (x : ℕ) : T.lower x =
    valueBias*(∑ q ∈ range (x%65536), T.slotSum ((x>>>16)+q)) +
      weightBias*(∑ q ∈ range (x%65536), T.width ((x>>>16)+q)*slots (T.value ((x>>>16)+q))) := by
  have a : total (fun q => Nat.mul (force T.width (first x q)) (force T.slotsOf (first x q))) (size x) =
      ∑ q ∈ range (x%65536), T.width ((x>>>16)+q)*slots (T.value ((x>>>16)+q)) := by
    rw [total_eq]; simp only [force_eq,slotsOf]; rfl
  have b : total (fun q => force T.slotSum (first x q)) (size x) =
      ∑ q ∈ range (x%65536), T.slotSum ((x>>>16)+q) := by
    rw [total_eq]; simp only [force_eq]; rfl
  rw [lower,a,b]
  exact plain_lower _ _ _ _

theorem column_int (n K J L U V : ℕ) (a c v : ℕ → ℕ)
    (hu : U = (∑ q ∈ range n, a q*c q) + (∑ q ∈ range n, v q)*(K*J) + L)
    (hv : V = J*(∑ q ∈ range n, a q) + K*(∑ q ∈ range n, v q*c q)) (le : V ≤ U) :
    ∑ q ∈ range n, ((a q:ℤ) - v q*(K:ℤ))*((c q:ℤ)-(J:ℤ)) = ((Nat.sub U V:ℕ):ℤ) - (L:ℤ) := by
  rw [show Nat.sub U V = U - V from rfl,Nat.cast_sub le,hu,hv]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum]
  rw [add_sub_right_comm,add_sub_cancel_right,sum_mul,mul_sum,mul_sum,← sum_add_distrib,
    ← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by ring

theorem fold_balls (z : ℕ → ℤ) (b e : ℕ → ℕ) (f : ℕ → Ball → Ball) (n : ℕ)
    (h : ∀ q s, f q s = (⟨⟨z q,b q⟩,e q,true⟩ : Ball).add s) :
    (List.range n).foldr f (Ball.literal 0) =
      ⟨⟨∑ q ∈ range n, z q,∑ q ∈ range n, b q⟩,∑ q ∈ range n, e q,true⟩ := by
  simp only [← list_sum]
  induction List.range n with
  | nil => rw [List.foldr_nil,zero_ball]; rfl
  | cons a l ih => rw [List.foldr_cons,ih,h]; rfl

theorem exact_sum (x : ℕ) : T.exact x =
    ⟨⟨∑ q ∈ range (x%65536), ((T.slotSum ((x>>>16)+q):ℤ) - T.width ((x>>>16)+q)*(weightBias:ℤ))*
      ((slots (T.value ((x>>>16)+q)):ℤ)-(valueBias:ℤ)),
      ∑ q ∈ range (x%65536), T.normSum ((x>>>16)+q)*normOf (T.value ((x>>>16)+q))⟩,
      ∑ q ∈ range (x%65536), T.massSum ((x>>>16)+q)*errOf (T.value ((x>>>16)+q)),true⟩ := by
  rw [exact,gather,bunches,Replay.block,part,List.range'_eq_map_range,List.map_map,List.foldr_map]
  exact fold_balls _ _ _ _ _ fun q s => congrArg (fun a => Ball.add a s) (T.bunch_term _)

theorem norm_eq (x : ℕ) : T.columnNorm x =
    ∑ q ∈ range (x%65536), T.normSum ((x>>>16)+q)*normOf (T.value ((x>>>16)+q)) := by
  rw [columnNorm,total_eq]; simp only [force_eq]; rfl

theorem err_eq (x : ℕ) : T.columnErr x =
    ∑ q ∈ range (x%65536), T.massSum ((x>>>16)+q)*errOf (T.value ((x>>>16)+q)) := by
  rw [columnErr,total_eq]; simp only [force_eq]; rfl

theorem code_eq (x : ℕ) (le : T.lower x ≤ T.upper x) :
    ∑ q ∈ range (x%65536), ((T.slotSum ((x>>>16)+q):ℤ) - T.width ((x>>>16)+q)*(weightBias:ℤ))*
      ((slots (T.value ((x>>>16)+q)):ℤ)-(valueBias:ℤ)) =
      ((Nat.sub (T.upper x) (T.lower x):ℕ):ℤ) - (longTop:ℤ) := by
  have u := T.upper_eq x
  rw [columnBias_eq] at u
  exact column_int _ _ _ _ _ _ _ _ _ u (T.lower_eq x) le

theorem exact_eq (x : ℕ) (h : Nat.ble (T.lower x) (T.upper x) = true) :
    T.exact x = biased longTop (T.column x) (T.columnNorm x) (T.columnErr x) := by
  rw [T.exact_sum,T.code_eq x (Nat.le_of_ble_eq_true h),← T.norm_eq,← T.err_eq,biased,column]

/-! The charge of a column. -/

def digitSum (u : ℕ) : ℕ := Nat.mod (spanOf longTop u (above 448 longTop u)) (2^448-1)

def longOK (u b : ℕ) : Bool :=
  and (Nat.beq (Nat.shiftRight u 94528) 0) <|
  and (Nat.beq (Nat.land (spanOf longTop u (above 448 longTop u)) longHigh) 0) <|
  Nat.ble (Nat.succ b) (2^447)

theorem long_size {u b : ℕ} (h : longOK u b = true) :
    (Packed.mk ((u:ℤ)-(longTop:ℤ)) b).safe = true ∧
    Dyad.size (Packed.read 15 14 ⟨(u:ℤ)-(longTop:ℤ),b⟩) = digitSum u := by
  simp only [longOK,Bool.and_eq_true] at h
  obtain ⟨h1,h2,h3⟩ := h
  have D := decoded (n := 211) longTop_eq longHigh_eq h1 h2
  constructor
  · refine decide_eq_true ?_
    rw [half_pow]
    exact Nat.le_of_ble_eq_true h3
  · rw [Packed.read]
    dsimp only
    rw [longTop_eq,← signed_wide D.bound]
    change Dyad.size (chunks _ 0 211 8) = _
    rw [chunks_eq D.half 8,size_canon]
    change _ = Nat.mod _ _
    rw [D.span]
    exact (sum_all (by omega) D.small).symm

def columnCheck (cols : ℕ → ℕ) (j : ℕ) : Bool :=
  and (Nat.ble (T.lower (cols j)) (T.upper (cols j))) <|
  force (fun u => longOK u (T.columnNorm (cols j))) (T.column (cols j))

def charge (cols caps : ℕ → ℕ) (j : ℕ) : ℕ :=
  Nat.mul (caps j) (Nat.add (force digitSum (T.column (cols j))) (T.columnErr (cols j)))

theorem cost_eq {cols caps : ℕ → ℕ} {j : ℕ} (h : T.columnCheck cols j = true) :
    Score.cost 15 14 (caps j) (T.exact (cols j)) = ⟨(T.charge cols caps j:ℕ),true⟩ := by
  rw [columnCheck,Bool.and_eq_true,force_eq] at h
  obtain ⟨a,b⟩ := long_size h.2
  rw [T.exact_eq _ h.1,Score.cost,Score.mk.injEq]
  constructor
  · rw [charge,force_eq]
    change ((caps j*(Dyad.size (Packed.read 15 14 ⟨_,_⟩) + _):ℕ):ℤ) = _
    rw [b]
    rfl
  · change (true && (Packed.mk _ _).safe) = true
    rw [a]
    rfl

def billOK (cols caps : ℕ → ℕ) (i n c : ℕ) : Bool :=
  and (loop (T.columnCheck cols) i n)
    (Nat.beq (total (fun q => force (T.charge cols caps) (Nat.add i q)) n) c)

theorem bill_priced {cols caps : ℕ → ℕ} {i n c : ℕ} (h : T.billOK cols caps i n c = true) :
    priced (Series.subtotal 15 14 caps (fun j => T.exact (cols j)) i n) (c:ℤ) = true := by
  rw [billOK,Bool.and_eq_true] at h
  have a := loop_holds h.1
  have b := Nat.eq_of_beq_eq_true h.2
  rw [total_eq] at b
  simp only [force_eq] at b
  have e : Series.subtotal 15 14 caps (fun j => T.exact (cols j)) i n =
      ⟨((∑ q ∈ range n, T.charge cols caps (i+q):ℕ):ℤ),true⟩ := by
    clear b h
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Series.subtotal_cons,T.cost_eq (a i le_rfl (by omega)),
        ih (i := i+1) (fun k u v => a k (by omega) (by omega)),Score.add,sum_range_succ']
      rw [Score.mk.injEq]
      refine ⟨?_,rfl⟩
      dsimp only
      rw [← Nat.cast_add,add_comm,add_zero]
      congr 2
      exact sum_congr rfl fun q _ => by rw [add_assoc,add_comm 1]
  rw [e,priced]
  refine Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true ?_⟩
  exact congrArg Nat.cast b

/-! The five columns that enter the joint charge. -/

def headOK (cols heads norms errs : ℕ → ℕ) (j : ℕ) : Bool :=
  and (Nat.ble (T.lower (cols j)) (T.upper (cols j))) <|
  and (Nat.beq (T.column (cols j)) (heads j)) <|
  and (Nat.beq (T.columnNorm (cols j)) (norms j)) (Nat.beq (T.columnErr (cols j)) (errs j))

theorem head_eq {cols heads norms errs : ℕ → ℕ} {j : ℕ}
    (h : T.headOK cols heads norms errs j = true) :
    T.exact (cols j) = biased longTop (heads j) (norms j) (errs j) := by
  simp only [headOK,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d⟩ := h
  rw [T.exact_eq _ a,Nat.eq_of_beq_eq_true b,Nat.eq_of_beq_eq_true c,Nat.eq_of_beq_eq_true d]

theorem heads_eq {cols heads norms errs caps : ℕ → ℕ} {d : ℕ} {b c : ℤ}
    (h : Holds (T.headOK cols heads norms errs) 0 5)
    (p : priced (Series.heads 15 14 d caps
      (fun j => biased longTop (heads j) (norms j) (errs j)) b) c = true) :
    priced (Series.heads 15 14 d caps (fun j => T.exact (cols j)) b) c = true := by
  have e (j : ℕ) (hj : j < 5) := T.head_eq (h j (Nat.zero_le _) hj)
  have s : Series.heads 15 14 d caps (fun j => T.exact (cols j)) b =
      Series.heads 15 14 d caps (fun j => biased longTop (heads j) (norms j) (errs j)) b := by
    rw [Series.heads,Series.heads]
    rw [e 0 (by omega),e 4 (by omega)]
    congr 3
    simp only [Series.subtotal_cons,e 1 (by omega),e 2 (by omega),e 3 (by omega)]
    rfl
  rw [s]
  exact p

theorem self_check (f : Values) (n : ℕ) : every (checkBall f f) 0 n = true := by
  rw [Replay.every,List.all_eq_true]
  intro i _
  simp [checkBall,sameBall]

end Tables

end Erdos1020.Slice.SignWitness.Rect
end
