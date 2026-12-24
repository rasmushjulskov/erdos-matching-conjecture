import Erdos1020General.SignWitnessWordGram

/-! Residual columns and the final score. One sum over the bunches of a
column gives its norm, both signs of its value and its error in separate
lanes. Columns are charged directly and need no literal of their own. -/

set_option exponentiation.threshold 4000

noncomputable section
namespace Erdos1020.Slice.SignWitness.Word
open Erdos1020.Dyad Finset Replay
open Erdos1020.Symbolic (Bunch)

def massAt (g : ℕ) : Mass := ⟨packedAt g,gsize g⟩

theorem size_parts (g : ℕ) : gsize g*(1-gsign g) + gsize g*gsign g = gsize g := by
  rw [← mul_add,show 1-gsign g+gsign g = 1 by have := gsign_lt g; omega,mul_one]

theorem weigh_eq (g : ℕ) : Mass.weigh 1 0 (packedAt g) = massAt g := by
  have s : (packedAt g).safe = true := by
    refine decide_eq_true ?_
    rw [half_pow]
    exact (Nat.mod_lt _ (Nat.two_pow_pos 128)).trans (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [Mass.weigh]
  rw [ite_eq_left s,packedAt,size_scalar,massAt,packedAt,Mass.mk.injEq]
  refine ⟨rfl,?_⟩
  obtain h | h : gsign g = 0 ∨ gsign g = 1 := by have := gsign_lt g; omega
  · rw [h]; simp
  · rw [h]; simp

theorem zero_mass : massAt 0 = Mass.zero := by
  have a : gsize 0 = 0 := rfl
  have b : normAt 0 = 0 := rfl
  rw [massAt,packedAt,a,b]
  simp [Mass.zero,Packed.zero]

/-- Norm, positive part and negative part in lanes of 512 bits. -/
def spread (g : ℕ) : ℕ :=
  Nat.add (normAt g) (Nat.shiftLeft (gsize g) (Nat.add 512 (Nat.mul 512 (gsign g))))

theorem spread_eq (g : ℕ) :
    spread g = normAt g + 2^512*(gsize g*(1-gsign g)) + 2^1024*(gsize g*gsign g) := by
  change normAt g + gsize g <<< (512+512*gsign g) = _
  rw [Nat.shiftLeft_eq]
  obtain h | h : gsign g = 0 ∨ gsign g = 1 := by have := gsign_lt g; omega
  · rw [h,Nat.mul_zero,Nat.add_zero,Nat.sub_zero,Nat.mul_zero,Nat.mul_zero,Nat.mul_one,
      Nat.add_zero,mul_comm (gsize g)]
  · rw [h,Nat.mul_one,Nat.sub_self,Nat.mul_zero,Nat.mul_zero,Nat.add_zero,Nat.mul_one,
      show 512+512 = 1024 from rfl,Nat.add_zero,mul_comm (gsize g)]

/-- The value of a coefficient, three lanes higher when it is negative. -/
def lift (v : ℕ) : ℕ := Nat.shiftLeft (sizeOf v) (Nat.mul 1536 (signOf v))

theorem lift_eq (v : ℕ) :
    lift v = sizeOf v*(1-signOf v) + 2^1536*(sizeOf v*signOf v) := by
  change sizeOf v <<< (1536*signOf v) = _
  rw [Nat.shiftLeft_eq]
  obtain h | h : signOf v = 0 ∨ signOf v = 1 := by have := sign_lt v; omega
  · rw [h,Nat.mul_zero,pow_zero,Nat.sub_zero,Nat.mul_zero,Nat.mul_zero,Nat.add_zero]
  · rw [h,Nat.mul_one,Nat.sub_self,Nat.mul_zero,Nat.zero_add,Nat.mul_one,mul_comm]

/-- The numerical tables of one point. -/
structure Tables where
  weights : ℕ
  gram : ℕ → ℕ
  values : ℕ
  coeff : ℕ → ℕ
  rowBits : ℕ
  rows : ℕ
  bunchBits : ℕ
  bunches : ℕ

namespace Tables
variable (T : Tables)

def weight (i : ℕ) : ℕ := clip T.weights 0 T.gram i
def value (i : ℕ) : ℕ := clip T.values 0 T.coeff i

/-- Sum over the rows of the bunch with item `y`. -/
def rowsOf (y : ℕ) : ℕ :=
  force (fun n => force (fun c => total (fun q => force (fun r => spread (T.weight r))
    (slot T.rowBits c q)) n) (cut T.rowBits T.rows (Nat.shiftRight y 32) n)) (Nat.mod y 65536)

def bunchOf (y : ℕ) : ℕ :=
  force (fun w => force (fun v => Nat.add (Nat.mul w (lift v))
      (Nat.shiftLeft (Nat.mul (Nat.add (slot 512 w 1) (slot 512 w 2)) (low v)) 3072))
    (force T.value (Nat.mod (Nat.shiftRight y 16) 65536))) (T.rowsOf y)

def column (x : ℕ) : ℕ :=
  force (fun n => force (fun c => total (fun q => force T.bunchOf (slot T.bunchBits c q)) n)
    (cut T.bunchBits T.bunches (Nat.shiftRight x 16) n)) (Nat.mod x 65536)

def colAt (u : ℕ) : Ball :=
  ⟨⟨((slot 512 u 1+slot 512 u 5:ℕ):ℤ)-(slot 512 u 2+slot 512 u 4:ℕ),
    slot 512 u 0+slot 512 u 3⟩,slot 512 u 6,true⟩

/-- The frozen column. -/
def exact (x : ℕ) : Ball :=
  gather (Replay.get T.weights (fun i => massAt (T.gram i)) Mass.zero)
    (Replay.get T.values (fun i => signedAt (T.coeff i)) (Ball.literal 0))
    (Replay.block (fun j => Replay.bunch (slot T.rowBits T.rows) (slot T.bunchBits T.bunches j)) x)

/-! One bunch. -/

def norms (y : ℕ) : ℕ :=
  ∑ q ∈ range (y%65536), normAt (T.weight (slot T.rowBits T.rows (y >>> 32+q)))
def ups (y : ℕ) : ℕ := ∑ q ∈ range (y%65536),
  gsize (T.weight (slot T.rowBits T.rows (y >>> 32+q)))*
    (1-gsign (T.weight (slot T.rowBits T.rows (y >>> 32+q))))
def downs (y : ℕ) : ℕ := ∑ q ∈ range (y%65536),
  gsize (T.weight (slot T.rowBits T.rows (y >>> 32+q)))*
    gsign (T.weight (slot T.rowBits T.rows (y >>> 32+q)))

theorem mass_sum (u : ℕ → ℕ) (l : List ℕ) :
    mass (fun i => massAt (u i)) l =
      ⟨⟨(((l.map fun i => gsize (u i)*(1-gsign (u i))).sum:ℕ):ℤ) -
          ((l.map fun i => gsize (u i)*gsign (u i)).sum:ℕ),(l.map fun i => normAt (u i)).sum⟩,
        (l.map fun i => gsize (u i)*(1-gsign (u i))).sum +
          (l.map fun i => gsize (u i)*gsign (u i)).sum⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (massAt (u i)).add (mass _ l) = _
    rw [ih]
    simp only [massAt,packedAt,Mass.add,Packed.add,List.map_cons,List.sum_cons,Mass.mk.injEq,
      Packed.mk.injEq,Nat.cast_add]
    refine ⟨⟨by ring,trivial⟩,?_⟩
    have := size_parts (u i)
    omega

theorem mass_part (y : ℕ) :
    mass (fun i => massAt (T.weight i)) (part (y >>> 32) (y%65536) (slot T.rowBits T.rows)) =
      ⟨⟨(T.ups y:ℤ)-(T.downs y:ℤ),T.norms y⟩,T.ups y+T.downs y⟩ := by
  rw [mass_sum,part,List.range'_eq_map_range]
  simp only [List.map_map]
  rfl

theorem rows_eq (y : ℕ) :
    T.rowsOf y = T.norms y + 2^512*T.ups y + 2^1024*T.downs y := by
  rw [rowsOf,force_eq,force_eq]
  change total _ (y%65536) = _
  rw [total_eq,norms,ups,downs,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [force_eq,show slot T.rowBits (cut T.rowBits T.rows (Nat.shiftRight y 32) (Nat.mod y 65536)) q =
    slot T.rowBits T.rows (y >>> 32+q) from cut_slot (mem_range.mp hq)]
  exact spread_eq _

theorem part_bound (f : ℕ → ℕ) (h : ∀ i, f i < 2^128) (y : ℕ) :
    ∑ q ∈ range (y%65536), f q < 2^144 := by
  have a : ∑ q ∈ range (y%65536), f q ≤ ∑ _q ∈ range (y%65536), 2^128 :=
    sum_le_sum fun q _ => (h q).le
  rw [sum_const,card_range,smul_eq_mul] at a
  refine a.trans_lt ?_
  rw [show 144 = 16+128 from rfl,pow_add 2 16]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) (Nat.two_pow_pos _)

theorem gsize_lt (g : ℕ) : gsize g < 2^128 := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem norms_lt (y : ℕ) : T.norms y < 2^144 :=
  part_bound (fun q => normAt (T.weight (slot T.rowBits T.rows (y >>> 32+q))))
    (fun _ => Nat.mod_lt _ (Nat.two_pow_pos _)) y

theorem both_lt (y : ℕ) : T.ups y+T.downs y < 2^144 := by
  rw [ups,downs,← sum_add_distrib]
  refine part_bound _ (fun q => ?_) y
  rw [size_parts]
  exact gsize_lt _

theorem three_slots {a b c : ℕ} (ha : a < 2^512) (hb : b < 2^512) (hc : c < 2^512) :
    slot 512 (a+2^512*b+2^1024*c) 1 = b ∧ slot 512 (a+2^512*b+2^1024*c) 2 = c := by
  have e : a+2^512*b+2^1024*c = ∑ i ∈ range 3, ([a,b,c].getD i 0)*2^(i*512) := by
    simp only [sum_range_succ,range_zero,sum_empty]
    change _ = 0+a*2^(0*512)+b*2^(1*512)+c*2^(2*512)
    rw [Nat.zero_mul,Nat.one_mul,pow_zero]
    ring
  have h : ∀ i < 3, [a,b,c].getD i 0 < 2^512 := by
    intro i hi
    interval_cases i
    exacts [ha,hb,hc]
  rw [e]
  exact ⟨slot_sum 512 _ 3 h 1 (by omega),slot_sum 512 _ 3 h 2 (by omega)⟩

/-- The seven lanes of a bunch. -/
def lanes (y i : ℕ) : ℕ :=
  let v := T.value (y >>> 16%65536)
  [T.norms y*(sizeOf v*(1-signOf v)),T.ups y*(sizeOf v*(1-signOf v)),
    T.downs y*(sizeOf v*(1-signOf v)),T.norms y*(sizeOf v*signOf v),T.ups y*(sizeOf v*signOf v),
    T.downs y*(sizeOf v*signOf v),(T.ups y+T.downs y)*low v].getD i 0

theorem bunch_eq (y : ℕ) : T.bunchOf y = ∑ i ∈ range 7, T.lanes y i*2^(i*512) := by
  rw [bunchOf,force_eq,force_eq,force_eq]
  change T.rowsOf y*lift (T.value (y >>> 16%65536)) +
    ((slot 512 (T.rowsOf y) 1+slot 512 (T.rowsOf y) 2)*low (T.value (y >>> 16%65536))) <<< 3072 = _
  have w {a : ℕ} (h : a < 2^144) : a < 2^512 := h.trans (Nat.pow_lt_pow_right (by omega) (by omega))
  have b := T.both_lt y
  obtain ⟨p,q⟩ := three_slots (w (T.norms_lt y)) (w ((Nat.le_add_right _ _).trans_lt b))
    (w ((Nat.le_add_left _ _).trans_lt b))
  rw [T.rows_eq,p,q,lift_eq,Nat.shiftLeft_eq]
  simp only [sum_range_succ,range_zero,sum_empty]
  generalize hv : T.value (y >>> 16%65536) = v
  have g0 : T.lanes y 0 = T.norms y*(sizeOf v*(1-signOf v)) := by rw [← hv]; rfl
  have g1 : T.lanes y 1 = T.ups y*(sizeOf v*(1-signOf v)) := by rw [← hv]; rfl
  have g2 : T.lanes y 2 = T.downs y*(sizeOf v*(1-signOf v)) := by rw [← hv]; rfl
  have g3 : T.lanes y 3 = T.norms y*(sizeOf v*signOf v) := by rw [← hv]; rfl
  have g4 : T.lanes y 4 = T.ups y*(sizeOf v*signOf v) := by rw [← hv]; rfl
  have g5 : T.lanes y 5 = T.downs y*(sizeOf v*signOf v) := by rw [← hv]; rfl
  have g6 : T.lanes y 6 = (T.ups y+T.downs y)*low v := by rw [← hv]; rfl
  rw [g0,g1,g2,g3,g4,g5,g6]
  have k (i : ℕ) : (2:ℕ)^(i*512) = (2^512)^i := by rw [mul_comm,pow_mul]
  rw [show (2:ℕ)^1024 = (2^512)^2 by rw [← pow_mul],show (2:ℕ)^1536 = (2^512)^3 by rw [← pow_mul],
    show (2:ℕ)^3072 = (2^512)^6 by rw [← pow_mul]]
  simp only [k]
  generalize (2:ℕ)^512 = B
  ring

variable {T}

/-- Every stored coefficient has room in its lanes. -/
def Room (T : Tables) : Prop := ∀ i, low (T.value i) < 2^190 ∧ sizeOf (T.value i) < 2^255

theorem getD_le {l : List ℕ} {b : ℕ} (h : ∀ a ∈ l, a ≤ b) (i : ℕ) : l.getD i 0 ≤ b := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact Nat.zero_le _
  | some a => exact h a (List.mem_of_getElem? e)

theorem lanes_lt (h : Room T) (y i : ℕ) : T.lanes y i ≤ 2^400 := by
  obtain ⟨a,b⟩ := h (y >>> 16%65536)
  have s := sign_lt (T.value (y >>> 16%65536))
  have x1 : sizeOf (T.value (y >>> 16%65536))*(1-signOf (T.value (y >>> 16%65536))) ≤ 2^255 :=
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (mul_one _)).trans b.le
  have x2 : sizeOf (T.value (y >>> 16%65536))*signOf (T.value (y >>> 16%65536)) ≤ 2^255 :=
    ((Nat.mul_le_mul_left _ (Nat.le_of_lt_succ s)).trans_eq (mul_one _)).trans b.le
  have n := T.norms_lt y
  have c := T.both_lt y
  have u : T.ups y ≤ 2^144 := (Nat.le_add_right _ _).trans c.le
  have d : T.downs y ≤ 2^144 := (Nat.le_add_left _ _).trans c.le
  have k {p q : ℕ} (hp : p ≤ 2^144) (hq : q ≤ 2^255) : p*q ≤ 2^400 :=
    (Nat.mul_le_mul hp hq).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
  have w : low (T.value (y >>> 16%65536)) ≤ 2^255 :=
    a.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine getD_le (fun a ha => ?_) i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [k n.le x1,k u x1,k d x1,k n.le x2,k u x2,k d x2,k c.le w]

theorem lane_sum (f : ℕ → ℕ) (h : ∀ q, f q ≤ 2^400) (x : ℕ) :
    ∑ q ∈ range (x%65536), f q < 2^416 := by
  have a : ∑ q ∈ range (x%65536), f q ≤ ∑ _q ∈ range (x%65536), 2^400 := sum_le_sum fun q _ => h q
  rw [sum_const,card_range,smul_eq_mul] at a
  refine a.trans_lt ?_
  rw [show 416 = 16+400 from rfl,pow_add 2 16]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by omega)) (Nat.two_pow_pos _)

theorem column_sum (x : ℕ) : T.column x = ∑ q ∈ range (x%65536), ∑ i ∈ range 7,
    T.lanes (slot T.bunchBits T.bunches (x >>> 16+q)) i*2^(i*512) := by
  rw [column,force_eq,force_eq]
  change total _ (x%65536) = _
  rw [total_eq]
  refine sum_congr rfl fun q hq => ?_
  rw [force_eq,show slot T.bunchBits (cut T.bunchBits T.bunches (Nat.shiftRight x 16) (Nat.mod x 65536)) q =
    slot T.bunchBits T.bunches (x >>> 16+q) from cut_slot (mem_range.mp hq)]
  exact T.bunch_eq _

theorem column_slots (h : Room T) (x j : ℕ) (hj : j < 7) :
    slot 512 (T.column x) j =
      ∑ q ∈ range (x%65536), T.lanes (slot T.bunchBits T.bunches (x >>> 16+q)) j ∧
    slot 512 (T.column x) j < 2^416 := by
  have b (i : ℕ) : ∑ q ∈ range (x%65536), T.lanes (slot T.bunchBits T.bunches (x >>> 16+q)) i < 2^416 :=
    lane_sum _ (fun _ => lanes_lt h _ i) x
  have p : (2:ℕ)^416 ≤ 2^512 := Nat.pow_le_pow_right (by omega) (by omega)
  have s := slot_total (b := 512) (m := x%65536)
    (fun q i => T.lanes (slot T.bunchBits T.bunches (x >>> 16+q)) i)
    (n := 7) (fun i _ => (b i).trans_le p) j hj
  rw [← column_sum] at s
  exact ⟨s,by rw [s]; exact b j⟩

theorem gather_cons (u : ℕ → Mass) (b : Values) (x : Bunch) (l : List Bunch) :
    gather u b (x::l) = ((mass u x.rows).times (b x.id)).add (gather u b l) := rfl

theorem bunch_rows (r : Stream) (y : ℕ) :
    (Replay.bunch r y).rows = part (y >>> 32) (y%65536) r := rfl
theorem bunch_id (r : Stream) (y : ℕ) : (Replay.bunch r y).id = y >>> 16%65536 := rfl

theorem gather_list (l : List ℕ) :
    gather (fun i => massAt (T.weight i)) (fun i => signedAt (T.value i))
      (l.map fun y => Replay.bunch (slot T.rowBits T.rows) y) =
      ⟨⟨(((l.map fun y => T.lanes y 1).sum+(l.map fun y => T.lanes y 5).sum:ℕ):ℤ)-
          ((l.map fun y => T.lanes y 2).sum+(l.map fun y => T.lanes y 4).sum:ℕ),
        (l.map fun y => T.lanes y 0).sum+(l.map fun y => T.lanes y 3).sum⟩,
        (l.map fun y => T.lanes y 6).sum,true⟩ := by
  induction l with
  | nil => simp [gather,Ball.literal,Packed.scalar]
  | cons y l ih =>
    rw [List.map_cons,gather_cons,ih,bunch_rows,bunch_id,T.mass_part]
    have g0 : T.lanes y 0 = T.norms y*(sizeOf (T.value (y >>> 16%65536))*(1-signOf (T.value (y >>> 16%65536)))) := rfl
    have g1 : T.lanes y 1 = T.ups y*(sizeOf (T.value (y >>> 16%65536))*(1-signOf (T.value (y >>> 16%65536)))) := rfl
    have g2 : T.lanes y 2 = T.downs y*(sizeOf (T.value (y >>> 16%65536))*(1-signOf (T.value (y >>> 16%65536)))) := rfl
    have g3 : T.lanes y 3 = T.norms y*(sizeOf (T.value (y >>> 16%65536))*signOf (T.value (y >>> 16%65536))) := rfl
    have g4 : T.lanes y 4 = T.ups y*(sizeOf (T.value (y >>> 16%65536))*signOf (T.value (y >>> 16%65536))) := rfl
    have g5 : T.lanes y 5 = T.downs y*(sizeOf (T.value (y >>> 16%65536))*signOf (T.value (y >>> 16%65536))) := rfl
    have g6 : T.lanes y 6 = (T.ups y+T.downs y)*low (T.value (y >>> 16%65536)) := rfl
    simp only [List.map_cons,List.sum_cons]
    rw [g0,g1,g2,g3,g4,g5,g6]
    generalize T.value (y >>> 16%65536) = v
    simp only [signedAt,Mass.times,Ball.add,Packed.mul,Packed.add,Bool.and_true,Ball.mk.injEq,
      Packed.mk.injEq,and_true]
    have s : sizeOf v = sizeOf v*(1-signOf v)+sizeOf v*signOf v := by
      rw [← mul_add,show 1-signOf v+signOf v = 1 by have := sign_lt v; omega,mul_one]
    refine ⟨?_,?_⟩
    · push_cast; ring
    · conv_lhs => rw [s]
      ring

theorem exact_eq (h : Room T) (x : ℕ) : T.exact x = colAt (T.column x) := by
  rw [exact,clip_get T.weights 0 T.gram massAt _ zero_mass,
    clip_get T.values 0 T.coeff signedAt _ zero_signed]
  have e : Replay.block (fun j => Replay.bunch (slot T.rowBits T.rows) (slot T.bunchBits T.bunches j)) x =
      ((List.range (x%65536)).map fun q => slot T.bunchBits T.bunches (x >>> 16+q)).map
        fun y => Replay.bunch (slot T.rowBits T.rows) y := by
    rw [Replay.block,part,List.range'_eq_map_range,List.map_map,List.map_map]
    rfl
  rw [e]
  refine (gather_list _).trans ?_
  have s (j : ℕ) (hj : j < 7) : (((List.range (x%65536)).map
      fun q => slot T.bunchBits T.bunches (x >>> 16+q)).map fun y => T.lanes y j).sum =
      slot 512 (T.column x) j := by
    rw [(column_slots h x j hj).1,List.map_map]
    rfl
  rw [s 0 (by omega),s 1 (by omega),s 2 (by omega),s 3 (by omega),s 4 (by omega),s 5 (by omega),
    s 6 (by omega)]
  rfl

/-! Charges. -/

def charge (T : Tables) (runs caps : ℕ → ℕ) (j : ℕ) : ℕ :=
  force (fun u => force (fun p => force (fun n => Nat.mul (caps j)
      (Nat.add (Nat.add (Nat.sub p n) (Nat.sub n p)) (slot 512 u 6)))
    (Nat.add (slot 512 u 2) (slot 512 u 4))) (Nat.add (slot 512 u 1) (slot 512 u 5)))
    (T.column (runs j))

theorem cost_eq (h : Room T) (runs caps : ℕ → ℕ) (j : ℕ) :
    Score.cost 1 0 (caps j) (T.exact (runs j)) = ⟨(T.charge runs caps j:ℕ),true⟩ := by
  rw [exact_eq h,Score.cost,colAt,Score.mk.injEq]
  constructor
  · rw [charge,force_eq,force_eq,force_eq]
    dsimp only
    rw [size_scalar]
    change ((caps j*(_+_):ℕ):ℤ) = ((caps j*(_-_+(_-_)+_):ℕ):ℤ)
    congr 3
    change (((slot 512 (T.column (runs j)) 1+slot 512 (T.column (runs j)) 5:ℕ):ℤ)-
      (slot 512 (T.column (runs j)) 2+slot 512 (T.column (runs j)) 4:ℕ)).natAbs =
      (slot 512 (T.column (runs j)) 1+slot 512 (T.column (runs j)) 5) -
      (slot 512 (T.column (runs j)) 2+slot 512 (T.column (runs j)) 4) +
      ((slot 512 (T.column (runs j)) 2+slot 512 (T.column (runs j)) 4) -
      (slot 512 (T.column (runs j)) 1+slot 512 (T.column (runs j)) 5))
    generalize slot 512 (T.column (runs j)) 1+slot 512 (T.column (runs j)) 5 = a
    generalize slot 512 (T.column (runs j)) 2+slot 512 (T.column (runs j)) 4 = b
    omega
  · rw [Bool.true_and]
    refine decide_eq_true ?_
    have a := (column_slots h (runs j) 0 (by omega)).2
    have b := (column_slots h (runs j) 3 (by omega)).2
    refine (Nat.add_lt_add a b).trans_le ?_
    rw [← two_mul,← pow_succ',half_pow]
    exact Nat.pow_le_pow_right (by omega) (by omega)

def billOK (T : Tables) (runs caps : ℕ → ℕ) (i n c : ℕ) : Bool :=
  Nat.beq (total (fun q => force (T.charge runs caps) (Nat.add i q)) n) c

theorem bill_priced (h : Room T) {runs caps : ℕ → ℕ} {i n c : ℕ}
    (ok : T.billOK runs caps i n c = true) :
    priced (Replay.subtotal caps (fun j => T.exact (runs j)) i n) (c:ℤ) = true := by
  have b := Nat.eq_of_beq_eq_true ok
  rw [total_eq] at b
  simp only [force_eq] at b
  have e : Replay.subtotal caps (fun j => T.exact (runs j)) i n =
      ⟨((∑ q ∈ range n, T.charge runs caps (i+q):ℕ):ℤ),true⟩ := by
    clear b ok
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [Replay.subtotal_cons,cost_eq h,ih (i := i+1),Score.add,sum_range_succ']
      rw [Score.mk.injEq]
      refine ⟨?_,rfl⟩
      dsimp only
      rw [← Nat.cast_add,add_comm,add_zero]
      congr 2
      exact sum_congr rfl fun q _ => by rw [add_assoc,add_comm 1]
  rw [e,priced]
  refine Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true ?_⟩
  exact congrArg Nat.cast b

/-- The first five columns are compared with literals. -/
theorem heads_eq (h : Room T) {runs caps : ℕ → ℕ} {f : Values} {d : ℕ} {b c : ℤ}
    (ok : every (checkBall (fun j => colAt (T.column (runs j))) f) 0 5 = true)
    (p : priced (Replay.heads d caps f b) c = true) :
    priced (Replay.heads d caps (fun j => T.exact (runs j)) b) c = true := by
  have e (j : ℕ) (hj : j < 5) : T.exact (runs j) = f j :=
    (exact_eq h _).trans (ball_eq (every_at ok hj))
  have s : Replay.heads d caps (fun j => T.exact (runs j)) b = Replay.heads d caps f b := by
    rw [Replay.heads,Replay.heads]
    simp only [Replay.subtotal_cons,e 0 (by omega),e 1 (by omega),e 2 (by omega),e 3 (by omega),
      e 4 (by omega)]
    rfl
  rw [s]
  exact p

/-- The frozen reader on this payload. -/
theorem read_ok {z d r n m : ℕ} {payload : ByteArray} {ds : List ℕ} {layout : Symbolic.Layout}
    {c : Compiled} {runs caps : ℕ → ℕ} {f : Values} {a b : ℤ} (h : Room T)
    (size : payload.size = Binary.extent (.fixed z r) ds)
    (coeff : coefficients ⟨1,0⟩ (Make.fixed ⟨1,0⟩ z r) c = vec T.values (fun i => signedAt (T.coeff i)))
    (cols : layout.cols = vec n fun i => Replay.block
      (fun j => Replay.bunch (slot T.rowBits T.rows) (slot T.bunchBits T.bunches j)) (runs i))
    (grams : (Binary.hints (.fixed z r) ds payload).weights 1 0 ds =
      vec T.weights (fun i => packedAt (T.gram i)))
    (e : 5+m = n)
    (tail : priced (Replay.subtotal caps (fun j => T.exact (runs j)) 5 m) b = true)
    (first : every (checkBall (fun j => colAt (T.column (runs j))) f) 0 5 = true)
    (head : priced (Replay.heads d caps f b) a = true) :
    (Table.mk layout c ds d (vec n caps)).read (.fixed z r) payload = ⟨a,true⟩ := by
  refine read_fixed (f := fun j => T.exact (runs j)) size coeff cols grams ?_
    (final_eq e tail (heads_eq h first head))
  have s (i : ℕ) : sumAt T.weights (fun i => packedAt (T.gram i)) T.values
      (fun i => signedAt (T.coeff i)) (fun i => Replay.block
      (fun j => Replay.bunch (slot T.rowBits T.rows) (slot T.bunchBits T.bunches j)) (runs i)) i =
      T.exact (runs i) := by
    rw [sumAt,exact]
    simp only [weigh_eq]
  rw [Replay.every,List.all_eq_true]
  intro i _
  rw [checkBall,s]
  simp [sameBall]

end Tables

/-- Room for the coefficients that passed their product check. -/
theorem coeffs_room {word : ℕ → ℕ} {b items : ℕ} {runs h : ℕ → ℕ} {T : Tables} (hb : b ≤ 64)
    (hw : ∀ i, Fits (word i)) (ok : Holds (coeffOK word b items runs h T.coeff) 0 T.values) :
    T.Room := by
  have zero : low 0 < 2^190 ∧ sizeOf 0 < 2^255 := by decide +kernel
  refine fun i => clip_all (P := fun v => low v < 2^190 ∧ sizeOf v < 2^255) (fun i q => ?_) zero i
  have e := ok i (Nat.zero_le _) q
  simp only [coeffOK,force_eq] at e
  exact (coeff_eq e (row_form (items := items) (x := runs i) hb hw).2).2

#print axioms Tables.exact_eq
#print axioms Tables.bill_priced
#print axioms Tables.read_ok
#print axioms coeffs_room
end Erdos1020.Slice.SignWitness.Word
end
