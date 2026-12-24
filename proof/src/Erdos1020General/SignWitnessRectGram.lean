import Erdos1020General.SignWitnessRectValues
import Erdos1020General.SignWitnessSeriesGram

/-! Matrix entries read directly from the payload words, and their Gram
products. Entries and weights are stored in short biased lanes. Every
comparison is one equality of natural numbers in the frozen packing. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Rect
open Erdos1020.Dyad Finset Replay

/-! Floating point words. -/

def binary (word : ℕ) : ℕ := Nat.mod (Nat.shiftRight word 52) 2048

/-- The rounded magnitude. The doubled form also covers a zero shift. -/
def roundTo (n sh : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub (Nat.add (Nat.mul 2 n) (Nat.shiftLeft 1 sh))
    (Nat.sub 1 (Nat.mod (Nat.shiftRight n sh) 2))) (Nat.succ sh)

def magnitude (word b x scale : ℕ) : ℕ :=
  force (fun e => force (fun p => roundTo (Nat.shiftLeft
      (Nat.mul (Nat.add (Nat.mod word (2^52)) (Nat.mul (2^52) (Nat.sub 1 (Nat.sub 1 e)))) scale)
      (Nat.sub p (Nat.add 1075 (Nat.mul 4 x))))
    (Nat.sub (Nat.add 1075 (Nat.mul 4 x)) p)) (Nat.add (Nat.add e (Nat.sub 1 e)) b)) (binary word)

def negative (word : ℕ) : ℕ := Nat.mod (Nat.shiftRight word 63) 2

theorem round_nat (n sh : ℕ) : roundTo n sh = Binary.rounded n sh := by
  have h : ∀ q r t e : ℕ, r < t → e < 2 → q % 2 = e →
      (2*(q*t+r)+t-(1-e))/(t*2) = if 2*r > t ∨ (2*r = t ∧ e = 1) then q+1 else q := by
    intro q r t e hr he hq
    have s : 2*(q*t+r)+t-(1-e) = (2*r+t-(1-e)) + (t*2)*q := by
      have : 2*(q*t+r) = 2*r + (t*2)*q := by ring
      omega
    rw [s,Nat.add_mul_div_left _ _ (by omega)]
    split
    · rw [Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega),add_comm]
    · rw [Nat.div_eq_of_lt (by omega),zero_add]
  have pos := Nat.two_pow_pos sh
  have e : roundTo n sh = (2*n+2^sh-(1-n/2^sh%2))/(2^sh*2) := by
    change ((2*n + 1 <<< sh) - (1 - (n >>> sh)%2)) >>> (sh+1) = _
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.one_shiftLeft,pow_succ]
  have m := Nat.div_add_mod n (2^sh)
  rw [mul_comm] at m
  have k := h (n/2^sh) (n%2^sh) (2^sh) (n/2^sh%2) (Nat.mod_lt _ pos) (Nat.mod_lt _ (by omega)) rfl
  rw [m] at k
  rw [e,k,Binary.rounded]
  dsimp only
  by_cases z : sh = 0
  · subst z
    simp [Nat.mod_one]
  rw [ite_eq_right z]
  simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul]
  have r : n - n/2^sh*2^sh = n%2^sh := by omega
  rw [r]
  have p : 2^sh = 2*2^(sh-1) := by rw [← pow_succ']; congr 1; omega
  have c : (2*(n%2^sh) > 2^sh ∨ (2*(n%2^sh) = 2^sh ∧ n/2^sh%2 = 1)) ↔
      (2^(sh-1) < n%2^sh ∨ (n%2^sh = 2^(sh-1) ∧ n/2^sh%2 = 1)) := by omega
  simp only [c]

theorem integer_fast (w : Stream) (k x b scale : ℕ) :
    Series.integer w k x b scale =
      (magnitude (w k) b x scale:ℤ) - 2*((negative (w k)*magnitude (w k) b x scale:ℕ):ℤ) := by
  generalize hw : w k = word
  have e1 : (word / 256^6 % 256)/16 + 16*(word / 256^7 % 256 % 128) = binary word := by
    change _ = (word >>> 52) % 2048
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have s : word / 256^7 % 256 < 128 ↔ negative word = 0 := by
    change _ ↔ (word >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have n2 : negative word < 2 := Nat.mod_lt _ (by omega)
  have mag : magnitude word b x scale =
      if max (binary word) 1 + b < 1075+4*x then
        Binary.rounded ((word % 2^52 + if binary word = 0 then 0 else 2^52)*scale)
          (1075+4*x-(max (binary word) 1 + b))
      else ((word % 2^52 + if binary word = 0 then 0 else 2^52)*scale) <<<
        (max (binary word) 1 + b - (1075+4*x)) := by
    simp only [magnitude,force_eq]
    have a : Nat.add (Nat.add (binary word) (Nat.sub 1 (binary word))) b = max (binary word) 1 + b := by
      change binary word + (1-binary word) + b = _
      omega
    have c : Nat.mul (2^52) (Nat.sub 1 (Nat.sub 1 (binary word))) =
        if binary word = 0 then 0 else 2^52 := by
      change 2^52 * (1-(1-binary word)) = _
      split <;> omega
    rw [a,c,round_nat]
    change Binary.rounded (((word%2^52 + (if binary word = 0 then 0 else 2^52))*scale) <<< (_ - (1075+4*x))) ((1075+4*x) - _) = _
    generalize word%2^52 + (if binary word = 0 then 0 else 2^52) = v
    by_cases h : max (binary word) 1 + b < 1075+4*x
    · rw [ite_eq_left h,show max (binary word) 1 + b - (1075+4*x) = 0 by omega,Nat.shiftLeft_zero]
    · rw [ite_eq_right h,show 1075+4*x - (max (binary word) 1 + b) = 0 by omega,Binary.rounded,ite_eq_left rfl]
  simp only [Series.integer,hw]
  rw [e1,← mag]
  by_cases h : word / 256^7 % 256 < 128
  · rw [ite_eq_left h,s.mp h]; simp
  · have : negative word = 1 := by rw [s] at h; omega
    rw [ite_eq_right h,this]
    push_cast
    ring

/-! The fifteen coefficients of one entry. -/

def powerOf (i : ℕ) : ℕ := Nat.mod (Nat.shiftRight 0x12340123012010 (Nat.mul 4 i)) 16
def placeOf (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight 0x7001f8038005080690005401dc036404ec003801c00348001c01a400000 (Nat.mul 16 i)) 65536

def keyIndex (ratio i : ℕ) : Binary.Index := ⟨placeOf i/448,powerOf i,ratio^powerOf i⟩

theorem positions_eq (ratio : ℕ) :
    Binary.positions ratio 15 4 = (List.range 15).map (keyIndex ratio) := by
  have a : ((List.range 15).map (keyIndex ratio)) =
      [(0,0),(15,1),(1,0),(30,2),(16,1),(2,0),(45,3),(31,2),(17,1),(3,0),(60,4),(46,3),(32,2),
        (18,1),(4,0)].map (fun p : ℕ × ℕ => (⟨p.1,p.2,ratio^p.2⟩ : Binary.Index)) := by
    have e : ∀ i < 15, (placeOf i/448,powerOf i) =
        ([(0,0),(15,1),(1,0),(30,2),(16,1),(2,0),(45,3),(31,2),(17,1),(3,0),(60,4),(46,3),(32,2),
        (18,1),(4,0)] : List (ℕ × ℕ)).getD i (0,0) := by decide +kernel
    have f : ∀ i < 15, keyIndex ratio i = (fun p : ℕ × ℕ => (⟨p.1,p.2,ratio^p.2⟩ : Binary.Index))
        (([(0,0),(15,1),(1,0),(30,2),(16,1),(2,0),(45,3),(31,2),(17,1),(3,0),(60,4),(46,3),(32,2),
        (18,1),(4,0)] : List (ℕ × ℕ)).getD i (0,0)) := by
      intro i hi
      rw [← e i hi]
      rfl
    rw [List.map_congr_left (fun i hi => f i (List.mem_range.mp hi))]
    rfl
  rw [a]
  simp [Binary.positions,List.range_succ]

/-- Digits listed by a function, with zero digits left out. -/
theorem listed_digits (v : ℕ → ℤ) (key : ℕ → ℕ) (n : ℕ)
    (deg : ∀ i < n, degree 15 (key i) ≤ 4) :
    Hints.digit 15 4 ((List.range n).filterMap fun i => if v i = 0 then none else some (key i,v i)) =
      ⟨∑ i ∈ range n, v i <<< (448*key i),∑ i ∈ range n, (v i).natAbs⟩ := by
  rw [Hints.digit,List.filter_eq_self.mpr]
  · simp only [← list_sum]
    rw [Packed.fromDigits,Packed.mk.injEq]
    induction List.range n with
    | nil => exact ⟨rfl,rfl⟩
    | cons a l ih =>
      by_cases h : v a = 0
      · simp [h,ih.1,ih.2]
      · simp only [List.filterMap_cons,ite_eq_right h,code,size,ih.1,ih.2,List.map_cons,
          List.sum_cons]
        exact ⟨rfl,trivial⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := List.mem_filterMap.mp hx
    by_cases h : v i = 0
    · rw [ite_eq_left h] at e; exact absurd e (by simp)
    rw [ite_eq_right h,Option.some.injEq] at e
    subst e
    exact decide_eq_true (deg i (List.mem_range.mp hi))

/-- Bounded access to the payload words. -/
def wordOf (n : ℕ) (raw : ℕ → ℕ) (i : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) 0 (raw i) (Nat.ble (Nat.succ i) n)

theorem wordOf_eq (n : ℕ) (raw : ℕ → ℕ) : wordOf n raw = Replay.get n raw 0 := by
  funext i
  by_cases h : i < n
  · rw [Replay.get,ite_eq_left h,wordOf,show Nat.ble (Nat.succ i) n = true from Nat.ble_eq_true_of_le h]
  · have e : Nat.ble (Nat.succ i) n = false := by
      rw [Bool.eq_false_iff]; exact fun q => h (Nat.le_of_ble_eq_true q)
    rw [Replay.get,ite_eq_right h,wordOf,e]

def partAt (ratio b word i : ℕ) : ℕ := magnitude word b (powerOf i) (Nat.pow ratio (powerOf i))

def placed (ratio b : ℕ) (words : ℕ → ℕ) (s t i : ℕ) : ℕ :=
  Nat.shiftLeft (partAt ratio b (force words (Nat.add s (Nat.mul t i))) i) (placeOf i)

/-- `E` holds the biased slots of the entry and `B` its norm. -/
def entryOK (ratio b : ℕ) (words : ℕ → ℕ) (s t E K B : ℕ) : Bool :=
  and (Nat.beq (total (fun i => partAt ratio b (force words (Nat.add s (Nat.mul t i))) i) 15) B) <|
  Nat.beq (Nat.add (total (placed ratio b words s t) 15) K)
    (Nat.add E (Nat.mul 2 (total (fun i =>
      Nat.mul (negative (force words (Nat.add s (Nat.mul t i)))) (placed ratio b words s t i)) 15)))

theorem entry_eq {ratio b n s t E K B : ℕ} {raw : ℕ → ℕ}
    (h : entryOK ratio b (wordOf n raw) s t E K B = true) :
    Hints.digit 15 4 (Series.coeffs (Replay.get n raw 0) (Binary.positions ratio 15 4) s t b) =
      ⟨(E:ℤ)-(K:ℤ),B⟩ := by
  rw [entryOK,Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  rw [total_eq] at h1
  change total _ 15 + K = E + 2*total _ 15 at h2
  rw [total_eq,total_eq] at h2
  simp only [placed,force_eq] at h1 h2
  let m := fun i => partAt ratio b (wordOf n raw (s+t*i)) i
  let g := fun i => negative (wordOf n raw (s+t*i))
  let v : ℕ → ℤ := fun i => (m i:ℤ) - 2*((g i*m i:ℕ):ℤ)
  have vi (i : ℕ) : Series.integer (Replay.get n raw 0) (s+t*i) (keyIndex ratio i).x b
      (keyIndex ratio i).scale = v i := by
    rw [integer_fast,← wordOf_eq]
    rfl
  have g2 (i : ℕ) : g i < 2 := Nat.mod_lt _ (by omega)
  have zip : (Binary.positions ratio 15 4).zipIdx =
      (List.range 15).map (fun i => (keyIndex ratio i,i)) := by
    rw [positions_eq]
    rfl
  have e : Series.coeffs (Replay.get n raw 0) (Binary.positions ratio 15 4) s t b =
      (List.range 15).filterMap fun i => if v i = 0 then none else some (placeOf i/448,v i) := by
    rw [Series.coeffs,zip,List.filterMap_map]
    congr 1
    funext i
    simp only [Function.comp_apply,vi]
    rfl
  rw [e,listed_digits v (fun i => placeOf i/448) 15 (by decide +kernel),Packed.mk.injEq]
  constructor
  · have place : ∀ i < 15, 448*(placeOf i/448) = placeOf i := by decide +kernel
    have q := congrArg (Nat.cast : ℕ → ℤ) h2
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_sum] at q
    have r : ∑ i ∈ range 15, v i <<< (448*(placeOf i/448)) =
        (∑ i ∈ range 15, (((m i) <<< placeOf i:ℕ):ℤ)) -
          2*∑ i ∈ range 15, ((g i * (m i <<< placeOf i):ℕ):ℤ) := by
      rw [mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [place i (mem_range.mp hi),Int.shiftLeft_eq',Nat.shiftLeft_eq]
      push_cast [v]
      ring
    rw [r]
    have q' : (∑ i ∈ range 15, (((m i) <<< placeOf i:ℕ):ℤ)) + K =
        E + 2*∑ i ∈ range 15, ((g i * (m i <<< placeOf i):ℕ):ℤ) := q
    linarith
  · rw [← h1]
    refine sum_congr rfl fun i _ => ?_
    change (v i).natAbs = m i
    dsimp only [v]
    obtain a | a : g i = 0 ∨ g i = 1 := by have := g2 i; omega
    · rw [a]; simp
    · rw [a]; omega

/-! Weight and root words. A weight has 45 lanes above 200 bits, and a
matrix entry has 15 lanes above 128 bits. -/

def weightSlots (w : ℕ) : ℕ := moves weightSteps (Nat.shiftRight w 200)
def weightNorm (w : ℕ) : ℕ := Nat.mod w (2^200)
def rootSlots (w : ℕ) : ℕ := moves rootSteps (Nat.shiftRight w 128)
def rootNorm (w : ℕ) : ℕ := Nat.mod w (2^128)

def weightAt (gram : ℕ → ℕ) (i : ℕ) : Packed :=
  ⟨(weightSlots (gram i):ℤ)-(weightBias:ℤ),weightNorm (gram i)⟩

/-- The first six entries are the free weights themselves. -/
def rootAt (gram root : ℕ → ℕ) (i : ℕ) : Packed :=
  if i < 6 then weightAt gram i else
    ⟨(rootSlots (root i):ℤ)-(rootBias:ℤ),rootNorm (root i)⟩

variable {gram root raw place : ℕ → ℕ} {ratio count n m k i j r : ℕ} {ds : List ℕ}

def freeCheck (ratio count : ℕ) (raw gram : ℕ → ℕ) (i : ℕ) : Bool :=
  entryOK ratio 112 (wordOf count raw) (Nat.mul i 15) 1 (weightSlots (gram i)) weightBias
    (weightNorm (gram i))

theorem free_ok (h : Holds (freeCheck ratio count raw gram) 0 6) :
    every (Series.freeOK 15 4 (Binary.positions ratio 15 4) (Replay.get count raw 0)
      (rootAt gram root)) 0 6 = true := by
  apply Holds.every
  intro i _ hi
  have e := entry_eq (h i (Nat.zero_le _) hi)
  refine decide_eq_true ?_
  rw [show (Binary.positions ratio 15 4).length = 15 by rw [positions_eq]; rfl]
  rw [rootAt,ite_eq_left hi]
  exact e

/-- The start and the size of the block containing an entry. -/
def cellCheck (ratio count : ℕ) (raw place root : ℕ → ℕ) (e : ℕ) : Bool :=
  force (fun p => force (fun k => force (fun t =>
    entryOK ratio 56 (wordOf count raw) (Nat.add (Nat.mul k 15) (Nat.sub e k)) t
      (rootSlots (root e)) rootBias (rootNorm (root e))) (Nat.shiftRight p 20))
      (Nat.mod p (2^20))) (place e)

/-- Every entry of consecutive blocks has the stated start and size. -/
def placesOK (place : ℕ → ℕ) : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) fun n _ next k =>
    and (loop (fun e => and (Nat.beq (Nat.mod (place e) (2^20)) k)
      (Nat.beq (Nat.shiftRight (place e) 20) (Nat.mul n n))) k (Nat.mul n n)) <|
    force next (Nat.add k (Nat.mul n n))

theorem filled_ok (start : 6 ≤ k) (p : placesOK place ds k = true)
    (h : Holds (cellCheck ratio count raw place root) k (k+area ds)) :
    Series.filled 15 4 (Binary.positions ratio 15 4) (Replay.get count raw 0)
      (rootAt gram root) k ds = true := by
  induction ds generalizing k with
  | nil => rfl
  | cons n ds ih =>
    have p' : (loop (fun e => and (Nat.beq (Nat.mod (place e) (2^20)) k)
        (Nat.beq (Nat.shiftRight (place e) 20) (Nat.mul n n))) k (Nat.mul n n) &&
        force (placesOK place ds) (Nat.add k (Nat.mul n n))) = true := p
    rw [Bool.and_eq_true,force_eq] at p'
    have ar : area (n::ds) = n*n + area ds := by simp [area]
    rw [ar,← add_assoc] at h
    rw [Series.filled]
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih (k := k+n*n) (by omega) p'.2 fun e a b => h e (by omega) b⟩
    apply Holds.every
    intro j _ hj
    have q := loop_holds p'.1 (k+j) (by omega) (by change k+j < k+n*n; omega)
    simp only [Bool.and_eq_true] at q
    have c := h (k+j) (by omega) (by omega)
    simp only [cellCheck,force_eq] at c
    rw [Nat.eq_of_beq_eq_true q.1,Nat.eq_of_beq_eq_true q.2] at c
    have e := entry_eq c
    refine decide_eq_true ?_
    rw [show (Binary.positions ratio 15 4).length = 15 by rw [positions_eq]; rfl]
    rw [rootAt,ite_eq_right (by omega)]
    rw [show Nat.add (Nat.mul k 15) (Nat.sub (k+j) k) = k*15+j by
      change k*15+(k+j-k) = _; omega] at e
    exact e

/-! Gram products of two matrix rows. -/

def rowTotal (root : ℕ → ℕ) (n a : ℕ) : ℕ :=
  total (fun q => force (fun e => rootSlots (root e)) (Nat.add a q)) n

/-- `a` and `b` are the starts of two rows of length `n`. `f` is one on
the diagonal and two elsewhere. -/
def dotOK (root : ℕ → ℕ) (n a b f g : ℕ) : Bool :=
  and (Nat.beq (Nat.mul f (total (fun q => Nat.mul (rootNorm (root (Nat.add a q)))
    (rootNorm (root (Nat.add b q)))) n)) (weightNorm g)) <|
  Nat.beq (Nat.add (Nat.mul f (Nat.add
      (total (fun q => Nat.mul (force (fun e => rootSlots (root e)) (Nat.add a q))
        (force (fun e => rootSlots (root e)) (Nat.add b q))) n)
      (Nat.mul n (Nat.mul rootBias rootBias)))) weightBias)
    (Nat.add (weightSlots g) (Nat.mul f (Nat.mul rootBias
      (Nat.add (force (rowTotal root n) a) (force (rowTotal root n) b)))))

theorem product_total (v : Weights) (n a b : ℕ) :
    (List.range n).foldr (fun k s => ((v (a+k)).mul (v (b+k))).add s) Packed.zero =
      ⟨∑ k ∈ range n, (v (a+k)).z*(v (b+k)).z,∑ k ∈ range n, (v (a+k)).bound*(v (b+k)).bound⟩ := by
  simp only [← list_sum]
  induction List.range n with
  | nil => rfl
  | cons c l ih => rw [List.foldr_cons,ih]; rfl

theorem dot_eq {a b f : ℕ} {g : ℕ} (ha : 6 ≤ a) (hb : 6 ≤ b)
    (h : dotOK root n a b f g = true) :
    (Packed.mk (∑ k ∈ range n, (rootAt gram root (a+k)).z*(rootAt gram root (b+k)).z)
      (∑ k ∈ range n, (rootAt gram root (a+k)).bound*(rootAt gram root (b+k)).bound)).times f =
      ⟨(weightSlots g:ℤ)-(weightBias:ℤ),weightNorm g⟩ := by
  rw [dotOK,Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  simp only [rowTotal,force_eq] at h2
  rw [total_eq] at h1
  rw [total_eq,total_eq,total_eq] at h2
  have at' (a : ℕ) (ha : 6 ≤ a) (k : ℕ) : rootAt gram root (a+k) =
      ⟨(rootSlots (root (a+k)):ℤ)-(rootBias:ℤ),rootNorm (root (a+k))⟩ := by
    rw [rootAt,ite_eq_right (by omega)]
  simp only [at' a ha,at' b hb]
  rw [Packed.times,Packed.mk.injEq]
  constructor
  · let x := fun k => rootSlots (root (a+k))
    let y := fun k => rootSlots (root (b+k))
    have q : f*((∑ k ∈ range n, x k*y k) + n*(rootBias*rootBias)) + weightBias =
        weightSlots g + f*(rootBias*((∑ k ∈ range n, x k)+∑ k ∈ range n, y k)) := h2
    have q := congrArg (Nat.cast : ℕ → ℤ) q
    have r : ∑ k ∈ range n, ((x k:ℤ)-(rootBias:ℤ))*((y k:ℤ)-(rootBias:ℤ)) =
        ((∑ k ∈ range n, x k*y k:ℕ):ℤ) + n*((rootBias:ℤ)*rootBias) -
          rootBias*(((∑ k ∈ range n, x k:ℕ):ℤ)+((∑ k ∈ range n, y k:ℕ):ℤ)) := by
      simp only [Nat.cast_sum,Nat.cast_mul,mul_add,mul_sum]
      rw [show (n:ℤ)*((rootBias:ℤ)*rootBias) = ∑ _k ∈ range n, (rootBias:ℤ)*rootBias by
        rw [sum_const,card_range,nsmul_eq_mul]]
      rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    change (∑ k ∈ range n, ((x k:ℤ)-(rootBias:ℤ))*((y k:ℤ)-(rootBias:ℤ)))*(f:ℤ) = _
    rw [r]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul n,Nat.cast_mul rootBias,
      Nat.cast_add,Nat.cast_mul f,Nat.cast_mul rootBias,Nat.cast_add] at q
    linarith
  · dsimp only
    rw [Int.natAbs_natCast,mul_comm]
    exact h1

/-- Rows of a flat index: two starts, the length and the factor. -/
def pairCheck (pairs root gram : ℕ → ℕ) (i : ℕ) : Bool :=
  force (fun p => force (fun n => force (fun a => force (fun b =>
      dotOK root n a b (Nat.shiftRight p 52) (gram i))
      (Nat.mod (Nat.shiftRight p 20) (2^20))) (Nat.mod p (2^20)))
      (Nat.mod (Nat.shiftRight p 40) (2^12))) (pairs i)

def pairOf (n a b f : ℕ) : ℕ :=
  Nat.add a (Nat.add (Nat.mul (2^20) b) (Nat.add (Nat.mul (2^40) n) (Nat.mul (2^52) f)))

/-- One triangular block starting at entry `k` and weight `r`. -/
def blockRow (pairs : ℕ → ℕ) (n k i r : ℕ) : Bool :=
  loop (fun j => Nat.beq (pairs (Nat.add r j)) (pairOf n (Nat.add k (Nat.mul i n))
    (Nat.add k (Nat.mul j n)) (Nat.add 1 (Nat.sub 1 (Nat.sub (Nat.succ j) i))))) 0 (Nat.succ i)

def triangle (i : ℕ) : ℕ := Nat.div (Nat.mul i (Nat.succ i)) 2

def pairsOK (pairs : ℕ → ℕ) : List ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true) fun n _ next k r =>
    and (Nat.ble (Nat.succ n) (2^12)) <|
    and (Nat.ble (Nat.add k (Nat.mul n n)) (2^20)) <|
    and (loop (fun i => blockRow pairs n k i (Nat.add r (triangle i))) 0 n) <|
    force (fun k => force (next k) (Nat.add r (triangle n))) (Nat.add k (Nat.mul n n))

theorem pair_parts {n a b f : ℕ} (hn : n < 2^12) (ha : a < 2^20) (hb : b < 2^20) :
    Nat.mod (pairOf n a b f) (2^20) = a ∧
    Nat.mod (Nat.shiftRight (pairOf n a b f) 20) (2^20) = b ∧
    Nat.mod (Nat.shiftRight (pairOf n a b f) 40) (2^12) = n ∧
    Nat.shiftRight (pairOf n a b f) 52 = f := by
  change (a+(2^20*b+(2^40*n+2^52*f))) % 2^20 = a ∧ (a+(2^20*b+(2^40*n+2^52*f))) >>> 20 % 2^20 = b ∧
    (a+(2^20*b+(2^40*n+2^52*f))) >>> 40 % 2^12 = n ∧ (a+(2^20*b+(2^40*n+2^52*f))) >>> 52 = f
  simp only [Nat.shiftRight_eq_div_pow]
  omega

theorem triangle_succ (i : ℕ) : triangle (i+1) = triangle i + (i+1) := by
  change (i+1)*(i+1+1)/2 = i*(i+1)/2 + (i+1)
  rw [show (i+1)*(i+1+1) = i*(i+1) + (i+1)*2 by ring,Nat.add_mul_div_right _ _ (by omega)]

/-- A list of consecutive triangular rows. -/
theorem rows_part {f : ℕ → ℕ → Packed} {v : Weights} (n r : ℕ)
    (h : ∀ i < n, ∀ j ≤ i, f i j = v (r+triangle i+j)) :
    ((List.range n).flatMap fun i => (List.range (i+1)).map (f i)) = part r (triangle n) v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,ih fun i hi => h i (by omega),triangle_succ,part_add]
    congr 1
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [part,List.range'_eq_map_range,List.map_map]
    refine List.map_congr_left fun j hj => ?_
    exact h n (by omega) j (by have := List.mem_range.mp hj; omega)

def weightCount (ds : List ℕ) : ℕ := (ds.map triangle).sum

theorem tiles_ok {pairs : ℕ → ℕ} (start : 6 ≤ k) (p : pairsOK pairs ds k r = true)
    (h : Holds (pairCheck pairs root gram) r (r+weightCount ds)) :
    Series.tiles (rootAt gram root) k ds = part r (weightCount ds) (weightAt gram) := by
  induction ds generalizing k r with
  | nil => rfl
  | cons n ds ih =>
    have p' : (Nat.ble (Nat.succ n) (2^12) && (Nat.ble (Nat.add k (Nat.mul n n)) (2^20) &&
        (loop (fun i => blockRow pairs n k i (Nat.add r (triangle i))) 0 n &&
        force (fun k => force (pairsOK pairs ds k) (Nat.add r (triangle n)))
          (Nat.add k (Nat.mul n n))))) = true := p
    simp only [Bool.and_eq_true,force_eq] at p'
    obtain ⟨p1,p2,p3,p4⟩ := p'
    have p1 : n < 2^12 := Nat.le_of_ble_eq_true p1
    have p2 : k+n*n ≤ 2^20 := Nat.le_of_ble_eq_true p2
    have wc : weightCount (n::ds) = triangle n + weightCount ds := by simp [weightCount]
    rw [wc,← add_assoc] at h
    rw [Series.tiles,ih (k := k+n*n) (r := r+triangle n) (by omega) p4
      (fun e a b => h e (by omega) b),wc,part_add]
    congr 1
    refine rows_part n r fun i hi j hj => ?_
    have mono : triangle i + (i+1) ≤ triangle n := by
      have : ∀ m, i+1 ≤ m → triangle (i+1) ≤ triangle m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact le_rfl
        | succ m _ ih => rw [triangle_succ m]; omega
      rw [← triangle_succ]
      exact this n hi
    have a := loop_holds p3 i (by omega) (by omega)
    have b := loop_holds a j (by omega) (by change j < 0+(i+1); omega)
    have b := Nat.eq_of_beq_eq_true b
    change pairs (r+triangle i+j) = pairOf n (k+i*n) (k+j*n) (1+(1-(j+1-i))) at b
    have c := h (r+triangle i+j) (by omega) (by omega)
    have ri : i*n+n ≤ n*n := by
      calc i*n+n = (i+1)*n := by ring
        _ ≤ n*n := Nat.mul_le_mul_right _ hi
    have rj : j*n+n ≤ n*n := by
      calc j*n+n = (j+1)*n := by ring
        _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    have npos : 0 < n := by omega
    obtain ⟨c1,c2,c3,c4⟩ := pair_parts (f := 1+(1-(j+1-i))) p1
      (show k+i*n < 2^20 by omega) (show k+j*n < 2^20 by omega)
    simp only [pairCheck,force_eq] at c
    rw [b,c1,c2,c3,c4] at c
    have d := dot_eq (gram := gram) (by omega) (by omega) c
    have entry (x q : ℕ) (hx : x*n+n ≤ n*n) (hq : q < n) :
        Replay.get (n*n) (fun j => rootAt gram root (k+j)) Packed.zero (x*n+q) =
          rootAt gram root (k+x*n+q) := by
      rw [Replay.get,ite_eq_left (by omega),add_assoc]
    have s : productSum (Replay.get (n*n) (fun j => rootAt gram root (k+j)) Packed.zero) n i j =
        ⟨∑ q ∈ range n, (rootAt gram root (k+i*n+q)).z*(rootAt gram root (k+j*n+q)).z,
          ∑ q ∈ range n, (rootAt gram root (k+i*n+q)).bound*(rootAt gram root (k+j*n+q)).bound⟩ := by
      rw [productSum,← product_total (rootAt gram root) n (k+i*n) (k+j*n)]
      refine List.foldr_ext _ _ _ fun q hq s => ?_
      rw [entry i q ri (List.mem_range.mp hq),entry j q rj (List.mem_range.mp hq)]
    rw [gramRow]
    rw [s]
    split
    · rename_i lt
      rw [show 1+(1-(j+1-i)) = 2 by omega] at d
      exact d
    · rename_i ge
      rw [show 1+(1-(j+1-i)) = 1 by omega] at d
      refine Eq.trans ?_ d
      rw [Packed.times]
      simp

theorem all_weights {spot : Spot} {pairs : ℕ → ℕ} {a : ℕ} (scale : ratio < 256)
    (shape : spot.grid.step = 15) (level : spot.factors = 4)
    (free : Holds (freeCheck ratio count raw gram) 0 6)
    (places : placesOK place ds 6 = true) (pair : pairsOK pairs ds 6 6 = true)
    (cells : Holds (cellCheck ratio count raw place root) 6 (6+area ds))
    (dots : Holds (pairCheck pairs root gram) 6 (6+weightCount ds))
    (size : 6+weightCount ds = a) :
    (Binary.hints spot ds (Series.data ratio count raw)).weights spot.grid.step spot.factors ds =
      vec a (weightAt gram) := by
  refine Series.weights_eq (ps := Binary.positions ratio 15 4) (w := rootAt gram root)
    (m := ds.length) (t := weightCount ds) scale (by rw [shape,level]) ?_ ?_ ?_ le_rfl size ?_
  · rw [shape,level]; exact free_ok free
  · rw [shape,level]; exact filled_ok le_rfl places cells
  · refine decide_eq_true ?_
    rw [List.drop_zero,List.take_length]
    exact tiles_ok le_rfl pair dots
  · refine List.map_congr_left fun i hi => ?_
    rw [rootAt,ite_eq_left (by simpa [List.mem_range'_1] using hi)]

end Erdos1020.Slice.SignWitness.Rect
end
