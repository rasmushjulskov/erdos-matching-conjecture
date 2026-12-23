import Erdos1020General.SignWitnessDyadLiteral

/-! Tables and loops for kernel evaluation. A stream stored in a tree is
read as one natural number, and every loop is a single recursion on a
numeral. The first part repeats the small loop library of the rectangle
proofs, so that the two variants stay independent. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Word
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

/-- Entry `i` of a table with `size` words of equal width in each leaf. -/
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

/-! A stream as one number. -/

def glue (b : ℕ) (t : Pack.Tree) : ℕ :=
  Pack.Tree.rec (motive := fun _ => ℕ) (fun x => x)
    (fun k _ _ l r => Nat.add l (Nat.shiftLeft r (Nat.mul k b))) t

/-- Every left part of a fork fits below its right part. -/
def glued (b : ℕ) (t : Pack.Tree) : Bool :=
  Pack.Tree.rec (motive := fun _ => Bool) (fun _ => true)
    (fun k l _ u v => and (Nat.beq (Nat.shiftRight (glue b l) (Nat.mul k b)) 0) (and u v)) t

/-- Word `i` of a long number. -/
def slot (b x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul i b)) (Nat.pow 2 b)

theorem slot_eq (b x i : ℕ) : slot b x i = x/2^(i*b) % 2^b := by
  change (x >>> (i*b)) % 2^b = _
  rw [Nat.shiftRight_eq_div_pow]

theorem shift_lt {x k : ℕ} (h : Nat.beq (Nat.shiftRight x k) 0 = true) : x < 2^k := by
  have e : x >>> k = 0 := Nat.eq_of_beq_eq_true h
  rw [Nat.shiftRight_eq_div_pow] at e
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp e

theorem word_glue {b : ℕ} {t : Pack.Tree} (h : glued b t = true) (i : ℕ) :
    t.word b i = slot b (glue b t) i := by
  induction t generalizing i with
  | leaf x =>
    rw [slot_eq,Pack.Tree.word,Pack.digit,Nat.shiftRight_eq_div_pow,Nat.one_shiftLeft]
    rfl
  | fork k l r hl hr =>
    have h' : and (Nat.beq (Nat.shiftRight (glue b l) (Nat.mul k b)) 0)
      (and (glued b l) (glued b r)) = true := h
    rw [Bool.and_eq_true,Bool.and_eq_true] at h'
    obtain ⟨a,u,v⟩ := h'
    have low : glue b l < 2^(k*b) := shift_lt a
    have e : glue b (.fork k l r) = glue b l + 2^(k*b)*glue b r := by
      change glue b l + glue b r <<< (k*b) = _
      rw [Nat.shiftLeft_eq,mul_comm (glue b r)]
    rw [Pack.Tree.word,slot_eq,e]
    split
    · rename_i q
      rw [hl u,slot_eq]
      have p : 2^(k*b) = 2^(i*b)*(2^b*2^((k-i-1)*b)) := by
        rw [← pow_add,← pow_add]
        congr 1
        obtain ⟨j,rfl⟩ : ∃ j, k = i+1+j := ⟨k-i-1,by omega⟩
        rw [show i+1+j-i-1 = j by omega]
        ring
      rw [p,mul_assoc,mul_assoc,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.add_mul_mod_self_left]
    · rename_i q
      rw [hr v,slot_eq]
      have p : 2^(i*b) = 2^(k*b)*2^((i-k)*b) := by
        rw [← pow_add,← add_mul,Nat.add_sub_cancel' (not_lt.mp q)]
      rw [p,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt low,zero_add]

/-- The words `s,…,s+n-1` as a number of their own. -/
def cut (b x s n : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight x (Nat.mul s b)) (Nat.pow 2 (Nat.mul n b))

theorem cut_slot {b x s n j : ℕ} (h : j < n) : slot b (cut b x s n) j = slot b x (s+j) := by
  rw [slot_eq,slot_eq]
  change (x >>> (s*b)) % 2^(n*b) / 2^(j*b) % 2^b = _
  have p : 2^(n*b) = 2^(j*b)*(2^b*2^((n-j-1)*b)) := by
    rw [← pow_add,← pow_add]
    congr 1
    obtain ⟨i,rfl⟩ : ∃ i, n = j+1+i := ⟨n-j-1,by omega⟩
    rw [show j+1+i-j-1 = i by omega]
    ring
  rw [Nat.shiftRight_eq_div_pow,p,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,
    Nat.div_div_eq_div_mul,← pow_add,← add_mul]

theorem slot_lt (b x i : ℕ) : slot b x i < 2^b := Nat.mod_lt _ (Nat.two_pow_pos b)

/-- Bounded access with a default value. -/
def clip (n z : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) z (v i) (Nat.ble (Nat.succ i) n)

theorem clip_lt {n z i : ℕ} (v : ℕ → ℕ) (h : i < n) : clip n z v i = v i := by
  rw [clip,show Nat.ble (Nat.succ i) n = true from Nat.ble_eq_true_of_le h]

theorem clip_ge {n z i : ℕ} (v : ℕ → ℕ) (h : ¬ i < n) : clip n z v i = z := by
  have e : Nat.ble (Nat.succ i) n = false := by
    rw [Bool.eq_false_iff]; exact fun q => h (Nat.le_of_ble_eq_true q)
  rw [clip,e]

theorem clip_get {α : Type} (n z : ℕ) (v : ℕ → ℕ) (f : ℕ → α) (a : α) (h : f z = a) :
    Replay.get n (fun i => f (v i)) a = fun i => f (clip n z v i) := by
  funext i
  by_cases q : i < n
  · rw [Replay.get,ite_eq_left q,clip_lt v q]
  · rw [Replay.get,ite_eq_right q,clip_ge v q,h]

theorem clip_all {n z : ℕ} {v : ℕ → ℕ} {P : ℕ → Prop} (h : ∀ i < n, P (v i)) (hz : P z) (i : ℕ) :
    P (clip n z v i) := by
  by_cases q : i < n
  · rw [clip_lt v q]; exact h i q
  · rw [clip_ge v q]; exact hz

theorem self_check (f : Values) (n : ℕ) : every (checkBall f f) 0 n = true := by
  rw [Replay.every,List.all_eq_true]
  intro i _
  simp [checkBall,sameBall]

/-- Change bits of a single entry. This is only used to show that the
checks reject altered data. -/
def poke (f : ℕ → ℕ) (k d i : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (f i) (Nat.xor (f i) d) (Nat.beq i k)

#print axioms loop_holds
#print axioms word_glue
#print axioms cut_slot
end Erdos1020.Slice.SignWitness.Word
end
