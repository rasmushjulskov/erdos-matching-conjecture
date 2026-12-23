import Erdos1020General.SignWitnessWordForms
import Erdos1020General.SignWitnessSeriesWords

/-! Matrix entries read from the 64-bit payload words, and their Gram
products. An entry keeps its size in the lane of its sign, so one sum of
products gives the positive and the negative part together. -/

set_option exponentiation.threshold 2000

noncomputable section
namespace Erdos1020.Slice.SignWitness.Word
open Erdos1020.Dyad Finset Replay

/-! Lanes of equal width. -/

theorem slot_sum (b : ℕ) (c : ℕ → ℕ) (n : ℕ) (h : ∀ i < n, c i < 2^b) :
    ∀ j < n, slot b (∑ i ∈ range n, c i*2^(i*b)) j = c j := by
  induction n generalizing c with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    have e : ∑ i ∈ range (n+1), c i*2^(i*b) = c 0 + 2^b*∑ i ∈ range n, c (i+1)*2^(i*b) := by
      rw [sum_range_succ',mul_sum,add_comm,zero_mul,pow_zero,mul_one]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [add_mul,one_mul,pow_add]
      ring
    rw [e,slot_eq]
    cases j with
    | zero =>
      rw [zero_mul,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ j =>
      rw [add_mul,one_mul,pow_add,mul_comm (2^(j*b)),← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (h 0 (by omega)),zero_add,
        ← slot_eq]
      exact ih (fun i => c (i+1)) (fun i hi => h (i+1) (by omega)) j (by omega)

/-- A sum of laned numbers, lane by lane. -/
theorem slot_total {b n m : ℕ} (c : ℕ → ℕ → ℕ) (h : ∀ i < n, ∑ t ∈ range m, c t i < 2^b) :
    ∀ j < n, slot b (∑ t ∈ range m, ∑ i ∈ range n, c t i*2^(i*b)) j = ∑ t ∈ range m, c t j := by
  rw [sum_comm]
  simp only [← sum_mul]
  exact slot_sum b _ n h

/-! Floating point words. -/

def binary (word : ℕ) : ℕ := Nat.mod (Nat.shiftRight word 52) 2048

/-- The rounded magnitude. The doubled form also covers a zero shift. -/
def roundTo (n sh : ℕ) : ℕ :=
  Nat.shiftRight (Nat.sub (Nat.add (Nat.mul 2 n) (Nat.shiftLeft 1 sh))
    (Nat.sub 1 (Nat.mod (Nat.shiftRight n sh) 2))) (Nat.succ sh)

def magnitude (b word : ℕ) : ℕ :=
  force (fun e => force (fun p => roundTo (Nat.shiftLeft
      (Nat.add (Nat.mod word (2^52)) (Nat.mul (2^52) (Nat.sub 1 (Nat.sub 1 e))))
      (Nat.sub p 1075)) (Nat.sub 1075 p))
      (Nat.add (Nat.add e (Nat.sub 1 e)) b)) (binary word)

def negative (word : ℕ) : ℕ := Nat.mod (Nat.shiftRight word 63) 2

theorem negative_lt (word : ℕ) : negative word < 2 := Nat.mod_lt _ (by omega)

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

theorem integer_fast (w : Stream) (k b : ℕ) :
    Series.integer w k 0 b 1 = ((magnitude b (w k)*(1-negative (w k)):ℕ):ℤ) -
      (magnitude b (w k)*negative (w k):ℕ) := by
  generalize hw : w k = word
  have e1 : (word / 256^6 % 256)/16 + 16*(word / 256^7 % 256 % 128) = binary word := by
    change _ = (word >>> 52) % 2048
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have s : word / 256^7 % 256 < 128 ↔ negative word = 0 := by
    change _ ↔ (word >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have n2 := negative_lt word
  have mag : magnitude b word =
      if max (binary word) 1 + b < 1075+4*0 then
        Binary.rounded ((word % 2^52 + if binary word = 0 then 0 else 2^52)*1)
          (1075+4*0-(max (binary word) 1 + b))
      else ((word % 2^52 + if binary word = 0 then 0 else 2^52)*1) <<<
        (max (binary word) 1 + b - (1075+4*0)) := by
    simp only [magnitude,force_eq]
    have a : Nat.add (Nat.add (binary word) (Nat.sub 1 (binary word))) b = max (binary word) 1 + b := by
      change binary word + (1-binary word) + b = _
      omega
    have c : Nat.mul (2^52) (Nat.sub 1 (Nat.sub 1 (binary word))) =
        if binary word = 0 then 0 else 2^52 := by
      change 2^52 * (1-(1-binary word)) = _
      split <;> omega
    rw [a,c,round_nat]
    change Binary.rounded ((word%2^52 + (if binary word = 0 then 0 else 2^52)) <<< (_ - 1075)) (1075 - _) = _
    generalize word%2^52 + (if binary word = 0 then 0 else 2^52) = v
    rw [mul_one,Nat.mul_zero,Nat.add_zero]
    by_cases h : max (binary word) 1 + b < 1075
    · rw [ite_eq_left h,show max (binary word) 1 + b - 1075 = 0 by omega,Nat.shiftLeft_zero]
    · rw [ite_eq_right h,show 1075 - (max (binary word) 1 + b) = 0 by omega,Binary.rounded,ite_eq_left rfl]
  simp only [Series.integer,hw]
  rw [e1,← mag]
  by_cases h : word / 256^7 % 256 < 128
  · rw [ite_eq_left h,s.mp h]; simp
  · have : negative word = 1 := by rw [s] at h; omega
    rw [ite_eq_right h,this]
    simp

/-! The decoded payload. -/

def scaleAt (j : ℕ) : ℕ := if j < 6 then 112 else 56
def wordsOf (raw : Stream) (j : ℕ) : ℤ := Series.integer raw j 0 (scaleAt j) 1

theorem decode_data {ratio n m r : ℕ} {raw : Stream} {ds : List ℕ} (size : Binary.words ds = n) :
    Binary.hints (.fixed m r) ds (Series.data ratio n raw) = proposal ds (wordsOf raw) := by
  subst n
  have atWord (j : ℕ) (hj : j < 6+area ds) :
      Binary.integer (Series.data ratio (Binary.words ds) raw) j 0 (if j < 6 then 112 else 56) 1 =
        wordsOf raw j := by
    have q : get (Binary.words ds) raw 0 j = raw j := by
      rw [Replay.get,ite_eq_left (show j < Binary.words ds from hj)]
    rw [Series.integer_eq,wordsOf,scaleAt]
    simp only [Series.integer,q]
  have matrix := blocks_eq (a := Series.data ratio (Binary.words ds) raw) (i := 6) le_rfl
    (wordsOf raw) ds (by
      intro j low high
      simpa [not_lt.mpr low] using atWord j high)
  simp only [Binary.hints,Spot.grid,Spot.factors,positions,
    show pos.length = 1 from rfl,Nat.mul_one,matrix,proposal]
  congr 1
  apply vectors
  intro j hj
  rw [row_eq]
  simpa only [hj,ite_true] using congrArg mono (atWord j (by omega))

/-! Stored weights: a norm, a sign at bit 128 and a size above it. -/

def normAt (g : ℕ) : ℕ := Nat.mod g (2^128)
def gsign (g : ℕ) : ℕ := Nat.mod (Nat.shiftRight g 128) 2
def gsize (g : ℕ) : ℕ := Nat.mod (Nat.shiftRight g 129) (2^128)
def packedAt (g : ℕ) : Packed :=
  ⟨((gsize g*(1-gsign g):ℕ):ℤ)-(gsize g*gsign g:ℕ),normAt g⟩

theorem gsign_lt (g : ℕ) : gsign g < 2 := Nat.mod_lt _ (by omega)

/-- `c` times the difference and the sum of two parts. -/
def sameWeight (c p n g : ℕ) : Bool :=
  and (Nat.beq (normAt g) (Nat.mul c (Nat.add p n)))
    (Nat.beq (Nat.add (Nat.mul c p) (Nat.mul (gsize g) (gsign g)))
      (Nat.add (Nat.mul c n) (Nat.mul (gsize g) (Nat.sub 1 (gsign g)))))

theorem same_weight {c p n g : ℕ} (h : sameWeight c p n g = true) :
    packedAt g = ⟨(c:ℤ)*((p:ℤ)-n),c*(p+n)⟩ := by
  rw [sameWeight,Bool.and_eq_true] at h
  have a : normAt g = c*(p+n) := Nat.eq_of_beq_eq_true h.1
  have b : c*p + gsize g*gsign g = c*n + gsize g*(1-gsign g) := Nat.eq_of_beq_eq_true h.2
  rw [packedAt,a,Packed.mk.injEq]
  refine ⟨?_,rfl⟩
  have f := congrArg (Nat.cast : ℕ → ℤ) b
  simp only [Nat.cast_add,Nat.cast_mul] at f ⊢
  linear_combination -f

/-! Gram sums. -/

/-- Entry `j` in the lane of its sign. -/
def entryAt (raw : ℕ → ℕ) (j : ℕ) : ℕ :=
  force (fun w => Nat.shiftLeft (magnitude 56 w) (Nat.mul 256 (negative w))) (raw j)

def boundOK (raw : ℕ → ℕ) (j : ℕ) : Bool :=
  Nat.beq (Nat.shiftRight (force (magnitude 56) (raw j)) 120) 0

def dotSum (raw : ℕ → ℕ) (n a b : ℕ) : ℕ :=
  total (fun k => Nat.mul (force (entryAt raw) (Nat.add a k)) (force (entryAt raw) (Nat.add b k))) n

def gramOK (raw gram : ℕ → ℕ) (n o i j l : ℕ) : Bool :=
  force (fun s => sameWeight (Nat.succ (Nat.sub 1 (Nat.sub (Nat.succ l) i)))
      (Nat.add (Nat.mod s (2^256)) (Nat.shiftRight s 512)) (Nat.mod (Nat.shiftRight s 256) (2^256))
      (gram (Nat.add j l)))
    (dotSum raw n (Nat.add o (Nat.mul i n)) (Nat.add o (Nat.mul l n)))

def upAt (raw : ℕ → ℕ) (j : ℕ) : ℕ := magnitude 56 (raw j)*(1-negative (raw j))
def downAt (raw : ℕ → ℕ) (j : ℕ) : ℕ := magnitude 56 (raw j)*negative (raw j)

variable {raw gram : ℕ → ℕ} {n o i j l : ℕ}

theorem entry_eq (j : ℕ) : entryAt raw j = upAt raw j + 2^256*downAt raw j := by
  rw [entryAt,force_eq,upAt,downAt]
  change magnitude 56 (raw j) <<< (256*negative (raw j)) = _
  rw [Nat.shiftLeft_eq]
  obtain h | h : negative (raw j) = 0 ∨ negative (raw j) = 1 := by have := negative_lt (raw j); omega
  · rw [h]; simp
  · rw [h]; simp [mul_comm]

theorem parts_add (j : ℕ) : upAt raw j + downAt raw j = magnitude 56 (raw j) := by
  rw [upAt,downAt,← mul_add,show 1-negative (raw j)+negative (raw j) = 1 by
    have := negative_lt (raw j); omega,mul_one]

theorem parts_abs (j : ℕ) : ((upAt raw j:ℤ)-(downAt raw j:ℤ)).natAbs = upAt raw j + downAt raw j := by
  rw [parts_add,upAt,downAt]
  obtain h | h : negative (raw j) = 0 ∨ negative (raw j) = 1 := by have := negative_lt (raw j); omega
  · rw [h]; simp
  · rw [h]; simp

theorem dot_lanes {a b : ℕ} (hn : n < 2^16) (ha : ∀ k < n, boundOK raw (a+k) = true)
    (hb : ∀ k < n, boundOK raw (b+k) = true) :
    let s := dotSum raw n a b
    s % 2^256 + s >>> 512 = ∑ k ∈ range n,
      (upAt raw (a+k)*upAt raw (b+k) + downAt raw (a+k)*downAt raw (b+k)) ∧
    (s >>> 256) % 2^256 = ∑ k ∈ range n,
      (upAt raw (a+k)*downAt raw (b+k) + downAt raw (a+k)*upAt raw (b+k)) := by
  intro s
  have small {j : ℕ} (h : boundOK raw j = true) : upAt raw j + downAt raw j < 2^120 := by
    rw [parts_add]
    rw [boundOK,force_eq] at h
    exact shift_lt h
  let x := upAt raw
  let y := downAt raw
  have es : s = (∑ k ∈ range n, x (a+k)*x (b+k)) +
      2^256*(∑ k ∈ range n, (x (a+k)*y (b+k)+y (a+k)*x (b+k))) +
      2^512*(∑ k ∈ range n, y (a+k)*y (b+k)) := by
    change dotSum raw n a b = _
    rw [dotSum,total_eq,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [force_eq,force_eq]
    change entryAt raw (a+k)*entryAt raw (b+k) = _
    rw [entry_eq,entry_eq,show (2:ℕ)^512 = 2^256*2^256 by rw [← pow_add]]
    ring
  have all : (∑ k ∈ range n, x (a+k)*x (b+k)) +
      (∑ k ∈ range n, (x (a+k)*y (b+k)+y (a+k)*x (b+k))) +
      (∑ k ∈ range n, y (a+k)*y (b+k)) < 2^256 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    have t : ∑ k ∈ range n, (x (a+k)*x (b+k)+(x (a+k)*y (b+k)+y (a+k)*x (b+k))+y (a+k)*y (b+k)) ≤
        ∑ _k ∈ range n, 2^240 := by
      refine sum_le_sum fun k hk => ?_
      have p := small (ha k (mem_range.mp hk))
      have q := small (hb k (mem_range.mp hk))
      have r := Nat.mul_le_mul p.le q.le
      rw [← pow_add] at r
      refine le_trans (le_of_eq ?_) r
      ring
    rw [sum_const,card_range,smul_eq_mul] at t
    refine t.trans_lt ?_
    rw [show 256 = 16+240 from rfl,pow_add 2 16]
    exact Nat.mul_lt_mul_of_pos_right hn (Nat.two_pow_pos _)
  change _ = ∑ k ∈ range n, (x (a+k)*x (b+k)+y (a+k)*y (b+k)) ∧
    _ = ∑ k ∈ range n, (x (a+k)*y (b+k)+y (a+k)*x (b+k))
  rw [sum_add_distrib]
  generalize (∑ k ∈ range n, x (a+k)*x (b+k)) = u at es all ⊢
  generalize (∑ k ∈ range n, (x (a+k)*y (b+k)+y (a+k)*x (b+k))) = v at es all ⊢
  generalize (∑ k ∈ range n, y (a+k)*y (b+k)) = w at es all ⊢
  have hu : u < 2^256 := by omega
  have hv : v < 2^256 := by omega
  have e : s = u + 2^256*(v+2^256*w) := by
    rw [es,show (2:ℕ)^512 = 2^256*2^256 by rw [← pow_add]]; ring
  have f : s/2^256 = v+2^256*w := by
    rw [e,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hu,zero_add]
  refine ⟨?_,?_⟩
  · rw [Nat.shiftRight_eq_div_pow,show (2:ℕ)^512 = 2^256*2^256 by rw [← pow_add],
      ← Nat.div_div_eq_div_mul,f,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hv,
      zero_add,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
  · rw [Nat.shiftRight_eq_div_pow,f,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]

/-- The entries of a block, as the frozen verifier reads them. -/
theorem word_parts {j : ℕ} (h : 6 ≤ j) :
    wordsOf raw j = (upAt raw j:ℤ)-(downAt raw j:ℤ) := by
  rw [wordsOf,scaleAt,ite_eq_right (by omega),integer_fast,upAt,downAt]

theorem product_sum (v : Weights) (n i j : ℕ) :
    productSum v n i j = ⟨∑ k ∈ range n, (v (i*n+k)).z*(v (j*n+k)).z,
      ∑ k ∈ range n, (v (i*n+k)).bound*(v (j*n+k)).bound⟩ := by
  rw [productSum]
  have e (l : List ℕ) : l.foldr (fun k a => ((v (i*n+k)).mul (v (j*n+k))).add a) Packed.zero =
      ⟨(l.map fun k => (v (i*n+k)).z*(v (j*n+k)).z).sum,
        (l.map fun k => (v (i*n+k)).bound*(v (j*n+k)).bound).sum⟩ := by
    induction l with
    | nil => rfl
    | cons k l ih => rw [List.foldr_cons,ih]; rfl
  exact e _

theorem gram_row {n o i l j : ℕ} (hn : n < 2^16) (ho : 6 ≤ o)
    (small : ∀ k < n*n, boundOK raw (o+k) = true) (hi : i < n) (hl : l ≤ i)
    (h : gramOK raw gram n o i j l = true) :
    gramRow (get (n*n) (fun j => Packed.scalar (wordsOf raw (o+j))) Packed.zero) n i l =
      packedAt (gram (j+l)) := by
  have inside {i k : ℕ} (a : i < n) (b : k < n) : i*n+k < n*n := by
    calc i*n+k < i*n+n := by omega
      _ = (i+1)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right n a
  have hl' : l < n := by omega
  rw [gramOK,force_eq] at h
  obtain ⟨p,q⟩ := dot_lanes (raw := raw) (a := o+i*n) (b := o+l*n) hn
    (fun k a => by rw [add_assoc]; exact small _ (inside hi a))
    (fun k a => by rw [add_assoc]; exact small _ (inside hl' a))
  have e := same_weight h
  rw [show Nat.add (Nat.mod (dotSum raw n (Nat.add o (Nat.mul i n)) (Nat.add o (Nat.mul l n))) (2^256))
      (Nat.shiftRight (dotSum raw n (Nat.add o (Nat.mul i n)) (Nat.add o (Nat.mul l n))) 512) = _ from p,
    show Nat.mod (Nat.shiftRight (dotSum raw n (Nat.add o (Nat.mul i n)) (Nat.add o (Nat.mul l n))) 256)
      (2^256) = _ from q] at e
  change packedAt (gram (j+l)) = _ at e
  have at_ {i k : ℕ} (a : i < n) (b : k < n) :
      get (n*n) (fun j => Packed.scalar (wordsOf raw (o+j))) Packed.zero (i*n+k) =
        ⟨(upAt raw (o+i*n+k):ℤ)-(downAt raw (o+i*n+k):ℤ),upAt raw (o+i*n+k)+downAt raw (o+i*n+k)⟩ := by
    rw [Replay.get,ite_eq_left (inside a b),word_parts (by omega),← add_assoc,Packed.scalar,parts_abs]
  have s : productSum (get (n*n) (fun j => Packed.scalar (wordsOf raw (o+j))) Packed.zero) n i l =
      ⟨((∑ k ∈ range n, (upAt raw (o+i*n+k)*upAt raw (o+l*n+k) +
          downAt raw (o+i*n+k)*downAt raw (o+l*n+k)):ℕ):ℤ) -
        (∑ k ∈ range n, (upAt raw (o+i*n+k)*downAt raw (o+l*n+k) +
          downAt raw (o+i*n+k)*upAt raw (o+l*n+k)):ℕ),
        (∑ k ∈ range n, (upAt raw (o+i*n+k)*upAt raw (o+l*n+k) +
          downAt raw (o+i*n+k)*downAt raw (o+l*n+k))) +
        ∑ k ∈ range n, (upAt raw (o+i*n+k)*downAt raw (o+l*n+k) +
          downAt raw (o+i*n+k)*upAt raw (o+l*n+k))⟩ := by
    rw [product_sum,Packed.mk.injEq]
    constructor
    · rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [at_ hi (mem_range.mp hk),at_ hl' (mem_range.mp hk)]
      push_cast
      ring
    · rw [← sum_add_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [at_ hi (mem_range.mp hk),at_ hl' (mem_range.mp hk)]
      ring
  rw [e,gramRow,s]
  obtain c | c : l < i ∨ l = i := by omega
  · rw [ite_eq_left c,show Nat.succ (Nat.sub 1 (Nat.sub (Nat.succ l) i)) = 2 by
      change 1-(l+1-i)+1 = 2; omega,Packed.times,Packed.mk.injEq]
    exact ⟨mul_comm _ _,mul_comm _ _⟩
  · rw [ite_eq_right (by omega),show Nat.succ (Nat.sub 1 (Nat.sub (Nat.succ l) i)) = 1 by
      change 1-(l+1-i)+1 = 1; omega]
    simp

/-! Whole blocks. -/

def tri (n : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun i r => Nat.add r (Nat.succ i)) n

def squareOK (raw gram : ℕ → ℕ) (n o j : ℕ) : Bool :=
  and (loop (boundOK raw) o (Nat.mul n n)) <|
  loop (fun i => force (fun p => loop (gramOK raw gram n o i p) 0 (Nat.succ i)) (Nat.add j (tri i))) 0 n

theorem lower_part {v u : Weights} {n j : ℕ} (m : ℕ)
    (h : ∀ i < m, ∀ l ≤ i, gramRow v n i l = u (j+tri i+l)) :
    ((List.range m).flatMap fun i => (List.range (i+1)).map (gramRow v n i)) = part j (tri m) u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.flatMap_append,ih fun i hi => h i (by omega)]
    change _ = part j (tri m+(m+1)) u
    rw [part_add]
    congr 1
    rw [List.flatMap_singleton,part,List.range'_eq_map_range,List.map_map]
    refine List.map_congr_left fun l hl => ?_
    exact h m (by omega) l (Nat.le_of_lt_succ (List.mem_range.mp hl))

theorem square_eq {n o j : ℕ} (hn : n < 2^16) (ho : 6 ≤ o) (h : squareOK raw gram n o j = true) :
    lower (get (n*n) (fun j => Packed.scalar (wordsOf raw (o+j))) Packed.zero) n =
      part j (tri n) (fun i => packedAt (gram i)) := by
  rw [squareOK,Bool.and_eq_true] at h
  have small : ∀ k < n*n, boundOK raw (o+k) = true := fun k hk =>
    loop_holds h.1 (o+k) (by omega) (Nat.add_lt_add_left hk o)
  refine lower_part n fun i hi l hl => ?_
  have a := loop_holds h.2 i (Nat.zero_le _) (by omega)
  rw [force_eq] at a
  exact gram_row hn ho small hi hl (loop_holds a l (Nat.zero_le _) (by omega))

/-- Run through the block sizes with the next entry and the next weight. -/
def walk (raw gram : ℕ → ℕ) (ds : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun n _ r o j => and (Nat.ble (Nat.succ n) 65536) (and (squareOK raw gram n o j)
      (force (fun p => force (r p) (Nat.add j (tri n))) (Nat.add o (Nat.mul n n))))) ds

def tris (ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun n _ r => Nat.add (tri n) r) ds

theorem walk_eq {ds : List ℕ} {o j : ℕ} (ho : 6 ≤ o) (h : walk raw gram ds o j = true) :
    triangles (wordsOf raw) o ds = part j (tris ds) (fun i => packedAt (gram i)) := by
  induction ds generalizing o j with
  | nil => rfl
  | cons n ds ih =>
    have h' : and (Nat.ble (Nat.succ n) 65536) (and (squareOK raw gram n o j)
      (force (fun p => force (walk raw gram ds p) (Nat.add j (tri n))) (Nat.add o (Nat.mul n n)))) = true := h
    rw [Bool.and_eq_true,Bool.and_eq_true,force_eq,force_eq] at h'
    obtain ⟨a,b,c⟩ := h'
    rw [triangles,square_eq (Nat.le_of_ble_eq_true a) ho b]
    change _ = part j (tri n+tris ds) _
    rw [part_add]
    congr 1
    exact ih (by omega) c

def freeOK (raw gram : ℕ → ℕ) (i : ℕ) : Bool :=
  force (fun w => force (fun m => sameWeight 1 (Nat.mul m (Nat.sub 1 (negative w)))
    (Nat.mul m (negative w)) (gram i)) (magnitude 112 w)) (raw i)

theorem free_part (h : Holds (freeOK raw gram) 0 6) :
    part 0 6 (fun i => Packed.scalar (wordsOf raw i)) = part 0 6 (fun i => packedAt (gram i)) := by
  refine List.map_congr_left fun i hi => ?_
  have q : i < 6 := by simpa [List.mem_range'_1] using hi
  have e := h i (Nat.zero_le _) q
  rw [freeOK,force_eq,force_eq] at e
  have e := same_weight e
  rw [e,wordsOf,scaleAt,ite_eq_left q,integer_fast,Packed.scalar]
  change _ = Packed.mk ((1:ℕ)*(((magnitude 112 (raw i)*(1-negative (raw i)):ℕ):ℤ)-
    ((magnitude 112 (raw i)*negative (raw i):ℕ):ℤ))) (1*(magnitude 112 (raw i)*(1-negative (raw i))+
    magnitude 112 (raw i)*negative (raw i)))
  obtain h | h : negative (raw i) = 0 ∨ negative (raw i) = 1 := by have := negative_lt (raw i); omega
  · rw [h]; simp
  · rw [h]; simp

/-- All weights of the frozen verifier, from the payload words. -/
theorem weights_ok {ratio n m r g : ℕ} {ds : List ℕ} (size : Binary.words ds = n)
    (count : 6+tris ds = g) (free : Holds (freeOK raw gram) 0 6)
    (h : walk raw gram ds 6 6 = true) :
    (Binary.hints (.fixed m r) ds (Series.data ratio n raw)).weights 1 0 ds =
      vec g (fun i => packedAt (gram i)) := by
  subst g
  rw [decode_data size]
  apply Array.toList_inj.mp
  rw [vec_list,part_add,Nat.zero_add]
  simp only [Hints.weights,proposal,List.toList_toArray,gram_eq,walk_eq le_rfl h,free_eq,free_part free]

#print axioms integer_fast
#print axioms gram_row
#print axioms weights_ok
end Erdos1020.Slice.SignWitness.Word
end
