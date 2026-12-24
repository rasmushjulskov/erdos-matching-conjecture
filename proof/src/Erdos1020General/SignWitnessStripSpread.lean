import Erdos1020General.SignWitnessRectLanes

/-! Move short adjacent lanes to the wide slots of the frozen packing.
Every step moves a whole set of lanes by one power of two. The masks and
shifts are literals, checked once against the slot list. -/

namespace Erdos1020.Slice.SignWitness.Strip
open Rect
open Finset

/-- A sum of lanes of width `w` at arbitrary increasing positions. -/
def put (q c : ℕ → ℕ) (n : ℕ) : ℕ := ∑ k ∈ range n, c k * 2^q k

variable {w n j g : ℕ} {q c E : ℕ → ℕ} {b : ℕ → Bool}

theorem put_succ (q c : ℕ → ℕ) (n : ℕ) : put q c (n+1) = put q c n + c n * 2^q n :=
  sum_range_succ _ _

theorem put_lt (hq : ∀ k, q k + w ≤ q (k+1)) (hc : ∀ k < n, c k < 2^w) :
    put q c n < 2^q n := by
  induction n with
  | zero => exact Nat.two_pow_pos _
  | succ n ih =>
    have a := ih fun k hk => hc k (by omega)
    have b := Nat.mul_le_mul_right (2^q n) (hc n (by omega))
    have d : 2^w*2^q n ≤ 2^q (n+1) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by have := hq n; omega)
    rw [Nat.succ_mul] at b
    rw [put_succ]
    omega

theorem put_and (hq : ∀ k, q k + w ≤ q (k+1)) (hc : ∀ k < n, c k < 2^w) :
    put q c n &&& put q (fun k => if b k then 2^w-1 else 0) n =
      put q (fun k => if b k then c k else 0) n := by
  have pos := Nat.two_pow_pos w
  induction n with
  | zero => simp [put]
  | succ n ih =>
    rw [put_succ,put_succ,put_succ,
      and_split (put_lt hq fun k hk => hc k (by omega))
        (put_lt (w := w) hq fun k _ => by split <;> omega),ih fun k hk => hc k (by omega)]
    congr 2
    split
    · rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hc n (by omega))]
    · exact Nat.and_zero _

def move (mask shift x : ℕ) : ℕ :=
  Nat.add (Nat.sub x (Nat.land x mask)) (Nat.shiftLeft (Nat.land x mask) shift)

theorem move_put (hq : ∀ k, q k + w ≤ q (k+1)) (hc : ∀ k < n, c k < 2^w) (s : ℕ) :
    move (put q (fun k => if b k then 2^w-1 else 0) n) s (put q c n) =
      put (fun k => q k + if b k then s else 0) c n := by
  change put q c n - (put q c n &&& _) + (put q c n &&& _) <<< s = _
  rw [put_and hq hc]
  have e : put q c n = put q (fun k => if b k then 0 else c k) n +
      put q (fun k => if b k then c k else 0) n := by
    simp only [put,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by split <;> simp
  conv_lhs => lhs; rw [e,Nat.add_sub_cancel]
  rw [Nat.shiftLeft_eq]
  simp only [put,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split
  · rw [zero_mul,zero_add,pow_add,mul_assoc]
  · rw [zero_mul,zero_mul,add_zero,add_zero]

def level (w g : ℕ) (E : ℕ → ℕ) (j k : ℕ) := w*k + g*(2^j*(E k/2^j))

def maskAt (w g : ℕ) (E : ℕ → ℕ) (n j : ℕ) :=
  put (level w g E (j+1)) (fun k => if (E k).testBit j then 2^w-1 else 0) n

/-- Apply literal steps in order. Each step is a mask and a shift. -/
def moves (steps : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun a _ next x => next (move a.1 a.2 x)) steps x

def plan (w g : ℕ) (E : ℕ → ℕ) (n : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j+1 => (maskAt w g E n j,g*2^j) :: plan w g E n j

theorem level_step (w g : ℕ) (E : ℕ → ℕ) (j k : ℕ) :
    level w g E j k = level w g E (j+1) k + if (E k).testBit j then g*2^j else 0 := by
  have a := Nat.mod_add_div (E k/2^j) 2
  rw [Nat.div_div_eq_div_mul,← pow_succ] at a
  have t : (E k).testBit j = decide (E k/2^j % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold level
  rw [t]
  obtain h | h : E k/2^j % 2 = 0 ∨ E k/2^j % 2 = 1 := by omega
  · rw [ite_eq_right (by simp [h]),← a,h,pow_succ]
    ring
  · rw [ite_eq_left (by simp [h]),← a,h,pow_succ]
    ring

theorem level_gap (mono : ∀ k, E k ≤ E (k+1)) (j k : ℕ) :
    level w g E j k + w ≤ level w g E j (k+1) := by
  have : g*(2^j*(E k/2^j)) ≤ g*(2^j*(E (k+1)/2^j)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_le_div_right (mono k)))
  unfold level
  rw [mul_add,mul_one]
  omega

theorem moves_put (mono : ∀ k, E k ≤ E (k+1)) (hc : ∀ k < n, c k < 2^w) (j : ℕ) :
    moves (plan w g E n j) (put (level w g E j) c n) =
      put (fun k => w*k + g*E k) c n := by
  induction j with
  | zero =>
    have e : level w g E 0 = fun k => w*k + g*E k := by funext k; simp [level]
    change put _ _ _ = _
    rw [e]
  | succ j ih =>
    change moves (plan w g E n j) (move (maskAt w g E n j) (g*2^j) _) = _
    rw [maskAt,move_put (level_gap mono (j+1)) hc]
    have e : (fun k => level w g E (j+1) k + if (E k).testBit j then g*2^j else 0) =
        level w g E j := funext fun k => (level_step w g E j k).symm
    rw [e]
    exact ih

theorem spread_eq (mono : ∀ k, E k ≤ E (k+1)) (top : ∀ k < n, E k < 2^j)
    (hc : ∀ k < n, c k < 2^w) :
    moves (plan w g E n j) (lanes w c n) = put (fun k => w*k + g*E k) c n := by
  rw [← moves_put mono hc j]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [level,Nat.div_eq_of_lt (top k (mem_range.mp hk))]
  simp

/-! Slots of a triangle in the frozen grid with step 15. -/

def sel (d i : ℕ) : Bool := Nat.ble (i/1+i%1) d
def slotList (d : ℕ) : List ℕ := (List.range (1*d+1)).filter (sel d)
def rank (d i : ℕ) : ℕ := ((List.range i).filter (sel d)).length

structure Shape (d K w g J : ℕ) (slot : ℕ → ℕ) (steps : List (ℕ × ℕ)) : Prop where
  mono : ∀ k, (448*slot k-w*k)/g ≤ (448*slot (k+1)-w*(k+1))/g
  top : ∀ k < K, (448*slot k-w*k)/g < 2^J
  exact : ∀ k < K, w*k + g*((448*slot k-w*k)/g) = 448*slot k
  steps_eq : steps = plan w g (fun k => (448*slot k-w*k)/g) K J
  inside : ∀ k < K, slot k < 1*d+1 ∧ sel d (slot k) = true ∧ rank d (slot k) = k
  outside : ∀ i < 1*d+1, sel d i = true → rank d i < K ∧ slot (rank d i) = i

variable {d K J : ℕ} {slot : ℕ → ℕ} {steps : List (ℕ × ℕ)}

theorem Shape.sum {α : Type} [AddCommMonoid α] (s : Shape d K w g J slot steps) (n : ℕ)
    (hn : 1*d+1 ≤ n) (past : ∀ i, 1*d+1 ≤ i → sel d i = false) (F : ℕ → ℕ → α) :
    ∑ k ∈ range K, F k (slot k) = ∑ i ∈ range n, if sel d i then F (rank d i) i else 0 := by
  rw [← sum_filter]
  refine sum_nbij' slot (rank d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have a := s.inside k (mem_range.mp hk)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),a.2.1⟩
  · intro i hi
    have a := mem_filter.mp hi
    have b : i < 1*d+1 := by
      by_contra c
      rw [past i (by omega)] at a
      exact absurd a.2 (by simp)
    exact mem_range.mpr (s.outside i b a.2).1
  · intro k hk; exact (s.inside k (mem_range.mp hk)).2.2
  · intro i hi
    have a := mem_filter.mp hi
    have b : i < 1*d+1 := by
      by_contra c
      rw [past i (by omega)] at a
      exact absurd a.2 (by simp)
    exact (s.outside i b a.2).2
  · intro k hk; rw [(s.inside k (mem_range.mp hk)).2.2]

theorem Shape.moves (s : Shape d K w g J slot steps) (n : ℕ)
    (hn : 1*d+1 ≤ n) (past : ∀ i, 1*d+1 ≤ i → sel d i = false) {u : ℕ} (hu : u < 2^(w*K)) :
    moves steps u = lanes 448 (fun i => if sel d i then lane w u (rank d i) else 0) n := by
  conv_lhs => rw [← lanes_lane hu,s.steps_eq]
  rw [spread_eq s.mono s.top (fun k _ => lane_lt w u k)]
  have a : put (fun k => w*k + g*((448*slot k-w*k)/g)) (lane w u) K =
      ∑ k ∈ range K, lane w u k * 2^(448*slot k) :=
    sum_congr rfl fun k hk => by dsimp only; rw [s.exact k (mem_range.mp hk)]
  rw [a,s.sum n hn past (fun k i => lane w u k * 2^(448*i))]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : sel d i = true <;> simp [h]

theorem past_six {i : ℕ} (h : 1*10+1 ≤ i) : sel 10 i = false := by
  simp only [sel]
  rw [Bool.eq_false_iff]
  intro e
  have := Nat.le_of_ble_eq_true e
  omega

theorem past_eight {i : ℕ} (h : 1*14+1 ≤ i) : sel 14 i = false := by
  simp only [sel]
  rw [Bool.eq_false_iff]
  intro e
  have := Nat.le_of_ble_eq_true e
  omega

theorem past_four {i : ℕ} (h : 1*7+1 ≤ i) : sel 7 i = false := by
  simp only [sel]
  rw [Bool.eq_false_iff]
  intro e
  have := Nat.le_of_ble_eq_true e
  omega

end Erdos1020.Slice.SignWitness.Strip
