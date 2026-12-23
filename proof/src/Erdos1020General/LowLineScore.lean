import Erdos1020General.LowLineGram
import Erdos1020General.LowLineForm
import Erdos1020General.SymbolBundle

/-! The score of each column is one word with an explicit error. The charges of
all columns are added and compared with the constant column in one test. -/

open Finset
namespace Erdos1020.LowLine
open RankThree Symbolic

/-- Constants for the sum over the columns. -/
structure Sheet where
  Z : Frame
  Q : Load
  k : ℕ                 -- bits of a lane of an absolute value
  mask : ℕ
  top : ℕ               -- the word with lanes 2^(w-1), used only to propose absolute values
  cost : ℕ              -- 2^k (1+B)^(n+2) with the exponent of the weights
  W : ℕ → ℕ             -- weights
  A : ℕ → ℕ             -- coefficients and their errors
  g : ℕ → ℕ
  cap : ℕ → ℕ

namespace Sheet
variable (S : Sheet)

abbrev lanes : ℕ := 2*S.Z.n+3
abbrev all : ℕ := S.Z.s2*S.Z.s1

def ok : Bool := S.Z.ok && S.Q.ok && Nat.beq S.Q.w S.Z.w && Nat.ble S.k S.Z.w &&
  Nat.beq S.mask (LowLine.mask S.Z.w S.k S.lanes) &&
  Nat.beq S.cost (2^S.Q.k*(1+2^S.Z.w)^(S.Z.n+2)) &&
  Nat.ble (1024*(3*2^(S.Q.k+1))) S.Z.s2 && Nat.ble (602*(4096*(S.lanes*2^S.k))) S.all

structure Ok : Prop where
  Z : Frame.Ok S.Z
  Q : Load.Ok S.Q
  w : S.Q.w = S.Z.w
  k : S.k ≤ S.Z.w
  mask : S.mask = LowLine.mask S.Z.w S.k S.lanes
  cost : S.cost = 2^S.Q.k*(1+2^S.Z.w)^(S.Z.n+2)
  rows : 1024*(3*2^(S.Q.k+1)) ≤ S.Z.s2
  room : 602*(4096*(S.lanes*2^S.k)) ≤ S.all

variable {S}

theorem ok_iff (h : S.ok = true) : Ok S := by
  simp only [ok,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
  exact ⟨Frame.ok_iff h1,Load.ok_iff h2,h3,h4,h5,h6,h7,h8⟩

noncomputable def weight (S : Sheet) (s : ℝ) (i : ℕ) : ℝ := S.Q.value s (S.W i)
noncomputable def column (S : Sheet) (s : ℝ) (p : ℕ → ℝ) (l : List Bunch) : ℝ :=
  (l.map fun b => (b.rows.map (S.weight s)).sum * p b.id).sum

variable (S)

def heap : List ℕ → ℕ
  | [] => 0
  | i::l => S.W i + heap l
def s1 : List Bunch → ℕ
  | [] => 0
  | b::l => S.heap b.rows*S.A b.id + s1 l
def s2 : List Bunch → ℕ
  | [] => 0
  | b::l => S.heap b.rows + s2 l
def s3 : List Bunch → ℕ
  | [] => 0
  | b::l => b.rows.length*S.A b.id + s3 l
def s4 : List Bunch → ℕ
  | [] => 0
  | b::l => b.rows.length + s4 l
def s5 : List Bunch → ℕ
  | [] => 0
  | b::l => b.rows.length*S.g b.id + s5 l

noncomputable def heapRun {α : Type} (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → α) → α) (fun a n f => f a n)
    (fun i _ go a n f => force (Nat.add a (S.W i)) fun a => force (Nat.succ n) fun n => go a n f) l

/-- All five sums in one pass. -/
noncomputable def run {α : Type} (l : List Bunch) :
    ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → α) → α :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → ℕ → α) → α)
    (fun a b c d e f => f a b c d e)
    (fun t _ go a b c d e f => S.heapRun t.rows 0 0 fun h n => force t.id fun i => force (S.A i) fun z =>
      force (Nat.add a (Nat.mul h z)) fun a => force (Nat.add b h) fun b =>
      force (Nat.add c (Nat.mul n z)) fun c => force (Nat.add d n) fun d =>
      force (Nat.add e (Nat.mul n (S.g i))) fun e => go a b c d e f) l

theorem heapRun_eq {α : Type} (f : ℕ → ℕ → α) : ∀ (l : List ℕ) (a n : ℕ),
    S.heapRun l a n f = f (a+S.heap l) (n+l.length)
  | [],_,_ => rfl
  | i::l,a,n => by
    rw [heap,List.length_cons,← Nat.add_assoc,show n+(l.length+1) = n+1+l.length by omega,
      ← heapRun_eq f l]
    simp only [heapRun,force_eq]; rfl

theorem run_eq {α : Type} (f : ℕ → ℕ → ℕ → ℕ → ℕ → α) : ∀ (l : List Bunch) (a b c d e : ℕ),
    S.run l a b c d e f = f (a+S.s1 l) (b+S.s2 l) (c+S.s3 l) (d+s4 l) (e+S.s5 l)
  | [],_,_,_,_,_ => rfl
  | t::l,a,b,c,d,e => by
    simp only [s1,s2,s3,s4,s5,← Nat.add_assoc]
    rw [← run_eq f l]
    have : S.run (t::l) a b c d e f = S.heapRun t.rows 0 0 fun h n => force t.id fun i =>
      force (S.A i) fun z =>
      force (Nat.add a (Nat.mul h z)) fun a => force (Nat.add b h) fun b =>
      force (Nat.add c (Nat.mul n z)) fun c => force (Nat.add d n) fun d =>
      force (Nat.add e (Nat.mul n (S.g i))) fun e => S.run l a b c d e f := rfl
    rw [this,heapRun_eq]
    simp only [force_eq,Nat.zero_add]; rfl

variable {S} {s : ℝ} {p : ℕ → ℝ}

theorem weight_val (o : Ok S) (s : ℝ) {a : ℕ} (h : S.Q.fits a = true) :
    Val s S.Z.base (3*2^(S.Q.k+1)) a (real s S.Q.w 3 a) := by
  obtain ⟨l,b⟩ := Load.fits_sum o.Q h
  have := (word s l).weaken b
  rwa [o.w] at this ⊢

theorem bias_val (o : Ok S) (s : ℝ) :
    Val s S.Z.base (3*2^(S.Q.k+1)) S.Q.bias (real s S.Q.w 3 S.Q.bias) := by
  have := (word s (Load.bias_lt o.Q)).weaken (Load.bias_sum o.Q)
  rwa [o.w] at this ⊢

theorem heap_val (o : Ok S) (s : ℝ) (hw : ∀ i, S.Q.fits (S.W i) = true) : ∀ l : List ℕ,
    Val s S.Z.base (l.length*(3*2^(S.Q.k+1))) (S.heap l : ℕ)
      ((l.map (S.weight s)).sum + l.length*real s S.Q.w 3 S.Q.bias)
  | [] => by simpa [heap] using Val.nat (s := s) (B := S.Z.base) 0
  | i::l => by
    have := (weight_val o s (hw i)).add (heap_val o s hw l)
    have e : (i::l).length*(3*2^(S.Q.k+1)) = 3*2^(S.Q.k+1)+l.length*(3*2^(S.Q.k+1)) := by
      rw [List.length_cons]; ring
    have v : ((i::l).map (S.weight s)).sum + ((i::l).length:ℕ)*real s S.Q.w 3 S.Q.bias =
        real s S.Q.w 3 (S.W i) + ((l.map (S.weight s)).sum + l.length*real s S.Q.w 3 S.Q.bias) := by
      simp only [List.map_cons,List.sum_cons,List.length_cons,weight,Load.value]; push_cast; ring
    rw [e,v,heap]; exact_mod_cast this

theorem heap_abs (o : Ok S) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true) : ∀ l : List ℕ,
    |(l.map (S.weight s)).sum| ≤ l.length*(2^S.Q.k*(1+s)^2)
  | [] => by simp
  | i::l => by
    rw [List.map_cons,List.sum_cons,List.length_cons]
    refine (abs_add_le _ _).trans ?_
    have := add_le_add (Load.abs_value o.Q hs (hw i)) (heap_abs o hs hw l)
    push_cast; rw [weight]; linarith

/-- The data of a column: three words, their real values and the total error. -/
theorem column_near (o : Ok S) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true)
    (hp : ∀ i < 1105, Frame.Near S.Z s S.Z.bias S.Z.s1 (S.A i) (p i) (S.g i)) :
    ∀ l : List Bunch, (l.all fun b => Nat.blt b.id 1105) = true → ∃ a b c,
      Val s S.Z.base (s4 l*(3*2^(S.Q.k+1)*S.Z.s1)) (S.s1 l : ℕ) a ∧
      Val s S.Z.base (s4 l*(3*2^(S.Q.k+1))) (S.s2 l : ℕ) b ∧
      Val s S.Z.base (s4 l*S.Z.s1) (S.s3 l : ℕ) c ∧
      |S.column s p l*(2^S.Z.p*(1+s)^S.Z.n) -
        (a - real s S.Z.w (S.Z.n+1) S.Z.bias*b - real s S.Q.w 3 S.Q.bias*c +
          s4 l*(real s S.Q.w 3 S.Q.bias*real s S.Z.w (S.Z.n+1) S.Z.bias))| ≤
        S.s5 l*(2^S.Q.k*(1+s)^2*(1+s)^S.Z.n)
  | [],_ => ⟨0,0,0,by simpa [s1,s4] using Val.nat (s := s) (B := S.Z.base) 0,
      by simpa [s2,s4] using Val.nat (s := s) (B := S.Z.base) 0,
      by simpa [s3,s4] using Val.nat (s := s) (B := S.Z.base) 0,by simp [column,s4,s5]⟩
  | t::l,ok => by
    simp only [List.all_cons,Bool.and_eq_true,Nat.blt_eq] at ok
    obtain ⟨a,b,c,ha,hb,hc,q⟩ := column_near o hs hw hp l ok.2
    obtain ⟨u,hu,r⟩ := (hp _ ok.1).at_bias o.Z
    have H := heap_val o s hw t.rows
    have HA := heap_abs o hs hw t.rows
    set J := real s S.Q.w 3 S.Q.bias
    set K := real s S.Z.w (S.Z.n+1) S.Z.bias
    set h := (t.rows.map (S.weight s)).sum
    set n := t.rows.length
    refine ⟨(h+n*J)*u+a,(h+n*J)+b,n*u+c,?_,?_,?_,?_⟩
    · have := (H.mul hu).add ha
      rw [s1,s4]
      have e : (n+s4 l)*(3*2^(S.Q.k+1)*S.Z.s1) =
        n*(3*2^(S.Q.k+1))*S.Z.s1+s4 l*(3*2^(S.Q.k+1)*S.Z.s1) := by ring
      rw [e]; exact_mod_cast this
    · have := H.add hb
      rw [s2,s4,Nat.add_mul]; exact_mod_cast this
    · have := ((Val.nat (s := s) (B := S.Z.base) n).mul hu).add hc
      rw [s3,s4,Nat.add_mul]; exact_mod_cast this
    · have e : S.column s p (t::l) = h*p t.id + S.column s p l := by
        simp only [column,List.map_cons,List.sum_cons]; rfl
      rw [e,s4,s5]; push_cast
      calc _ = |h*(p t.id*(2^S.Z.p*(1+s)^S.Z.n)-(u-K)) + (S.column s p l*(2^S.Z.p*(1+s)^S.Z.n) -
            (a - K*b - J*c + s4 l*(J*K)))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ n*(2^S.Q.k*(1+s)^2)*(S.g t.id*(1+s)^S.Z.n) +
            S.s5 l*(2^S.Q.k*(1+s)^2*(1+s)^S.Z.n) := by
          refine add_le_add ?_ q
          rw [abs_mul]; exact mul_le_mul HA r (abs_nonneg _) (by positivity)
        _ = _ := by ring

variable (S)

/-- A proposal for the lanewise absolute value of `u-v`. Its two bounds are checked. -/
def guess (u v : ℕ) : ℕ :=
  force (u+S.top-v) fun t =>
    force (Nat.mul (Nat.shiftRight (Nat.land t S.top) (S.Z.w-1)) (2^S.Z.w-1)) fun m =>
      S.top+2*Nat.land t m-(2*Nat.land S.top m+t)

/-- Form a column and pass on its two words and its error. -/
noncomputable def open_ {α : Type} (l : List Bunch) (f : ℕ → ℕ → ℕ → ℕ → α) : α :=
  S.run l 0 0 0 0 0 fun a b c d e =>
    force (Nat.add a (Nat.mul d (Nat.mul S.Q.bias S.Z.bias))) fun u =>
      force (Nat.add (Nat.mul S.Z.bias b) (Nat.mul S.Q.bias c)) fun v => f u v d e

variable (cols : ℕ → List Bunch)

noncomputable def step (i a e : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (cols i).all (fun b => Nat.blt b.id 1105) && S.open_ (cols i) fun u v d x =>
    force (S.guess u v) fun t => Nat.ble d 1024 && Nat.ble (S.cap i) 4096 &&
      (Nat.blt t S.Z.room && Nat.beq (Nat.land t S.mask) 0) &&
      S.Z.least u (v+t) && S.Z.least v (u+t) &&
      force (a+S.cap i*t) fun a => force (e+S.cap i*x) fun e => f a e

/-- Columns `i` to `i+n-1` turn the charge `a,e` into `b,f`. -/
noncomputable def span (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ a e b f => Nat.beq a b && Nat.beq e f)
    (fun _ go i a e b f => S.step cols i a e fun a e => force (Nat.succ i) fun i => go i a e b f) n

/-- The constant column outweighs all charges. -/
noncomputable def last (a e : ℕ) : Bool :=
  (cols 0).all (fun b => Nat.blt b.id 1105) && S.open_ (cols 0) fun u v d x =>
    Nat.ble d 1024 && force (e+x+1) fun e => Nat.ble (e*(2^S.Q.k*2^(S.Z.n+2))) S.all &&
      S.Z.least (u+a+e*S.cost) v

variable {S cols}

theorem open_eq {α : Type} (l : List Bunch) (f : ℕ → ℕ → ℕ → ℕ → α) : S.open_ l f =
    f (S.s1 l+s4 l*(S.Q.bias*S.Z.bias)) (S.Z.bias*S.s2 l+S.Q.bias*S.s3 l) (s4 l) (S.s5 l) := by
  simp only [open_,run_eq,force_eq,Nat.zero_add]; rfl

/-- The two words of a column. -/
theorem column_words (o : Ok S) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true)
    (hp : ∀ i < 1105, Frame.Near S.Z s S.Z.bias S.Z.s1 (S.A i) (p i) (S.g i)) {l : List Bunch}
    (ok : (l.all fun b => Nat.blt b.id 1105) = true) (small : s4 l ≤ 1024) : ∃ u v,
      Val s S.Z.base (2*S.all) (S.s1 l+s4 l*(S.Q.bias*S.Z.bias) : ℕ) u ∧
      Val s S.Z.base (2*S.all) (S.Z.bias*S.s2 l+S.Q.bias*S.s3 l : ℕ) v ∧
      |S.column s p l*(2^S.Z.p*(1+s)^S.Z.n) - (u-v)| ≤ S.s5 l*(2^S.Q.k*(1+s)^2*(1+s)^S.Z.n) := by
  obtain ⟨a,b,c,ha,hb,hc,q⟩ := column_near o hs hw hp l ok
  have J := bias_val o s
  have K := o.Z.bias_val s
  have N := Val.nat (s := s) (B := S.Z.base) (s4 l)
  have size : s4 l*(3*2^(S.Q.k+1)*S.Z.s1) ≤ S.all := by
    calc _ = s4 l*(3*2^(S.Q.k+1))*S.Z.s1 := by ring
      _ ≤ 1024*(3*2^(S.Q.k+1))*S.Z.s1 := by gcongr
      _ ≤ _ := Nat.mul_le_mul_right _ o.rows
  refine ⟨_,_,Val.weaken (by exact_mod_cast ha.add (N.mul (J.mul K))) (by omega),
    Val.weaken (by exact_mod_cast (K.mul hb).add (J.mul hc)) (?_),?_⟩
  · have e1 : S.Z.s1*(s4 l*(3*2^(S.Q.k+1))) = s4 l*(3*2^(S.Q.k+1)*S.Z.s1) := by ring
    have e2 : 3*2^(S.Q.k+1)*(s4 l*S.Z.s1) = s4 l*(3*2^(S.Q.k+1)*S.Z.s1) := by ring
    rw [e1,e2]; omega
  · refine le_trans (le_of_eq ?_) q
    congr 1; ring

/-- The charge of columns `1` to `i-1`. -/
def Charge (S : Sheet) (cols : ℕ → List Bunch) (s : ℝ) (p y : ℕ → ℝ) (i a e : ℕ) : Prop :=
  1 ≤ i ∧ ∃ v, Val s S.Z.base ((i-1)*(4096*(S.lanes*2^S.k))) a v ∧
    (∑ j ∈ range (i-1), y (j+1)*S.column s p (cols (j+1)))*(2^S.Z.p*(1+s)^S.Z.n) ≤
      v + e*(2^S.Q.k*(1+s)^2*(1+s)^S.Z.n)

theorem Charge.start (S : Sheet) (cols : ℕ → List Bunch) (s : ℝ) (p y : ℕ → ℝ) :
    Charge S cols s p y 1 0 0 := ⟨le_rfl,0,by simpa using Val.nat (s := s) (B := S.Z.base) 0,by simp⟩

theorem step_sound (o : Ok S) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true)
    (hp : ∀ i < 1105, Frame.Near S.Z s S.Z.bias S.Z.s1 (S.A i) (p i) (S.g i)) {y : ℕ → ℝ}
    {i a e : ℕ} {f : ℕ → ℕ → Bool} (c : Charge S cols s p y i a e) (hy : |y i| ≤ S.cap i)
    (h : S.step cols i a e f = true) : ∃ b x, Charge S cols s p y (i+1) b x ∧ f b x = true := by
  simp only [step,open_eq,force_eq,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] at h
  obtain ⟨h1,⟨⟨⟨⟨h2,h3⟩,h4,h5⟩,h6⟩,h7⟩,h8⟩ := h
  obtain ⟨u,v,hu,hv,q⟩ := column_words o hs hw hp h1 h2
  set l := cols i
  set t := S.guess (S.s1 l+s4 l*(S.Q.bias*S.Z.bias)) (S.Z.bias*S.s2 l+S.Q.bias*S.s3 l)
  have T : Val s S.Z.base (S.lanes*2^S.k) t (real s S.Z.w S.lanes t) :=
    Frame.lanes_val o.k (by rw [← o.Z.room]; exact h4) (o.mask ▸ h5)
  set x := real s S.Z.w S.lanes t
  have ts : S.lanes*2^S.k ≤ S.all := by have := o.room; omega
  have b1 := o.Z.least_le hs hu (by exact_mod_cast hv.add T) h6 (by change _ ≤ 16*S.all; omega)
  have b2 := o.Z.least_le hs hv (by exact_mod_cast hu.add T) h7 (by change _ ≤ 16*S.all; omega)
  obtain ⟨i1,w,hv',sum⟩ := c
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' i1
  refine ⟨_,_,⟨by omega,w+S.cap (i+1)*x,?_,?_⟩,h8⟩
  · have := hv'.add ((Val.nat (s := s) (B := S.Z.base) (S.cap (i+1))).mul T)
    refine Val.weaken (by exact_mod_cast this) ?_
    rw [show i+1+1-1 = i+1 by omega,show i+1-1 = i by omega,Nat.add_mul i 1,one_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _
  · rw [Nat.add_sub_cancel] at sum ⊢
    rw [sum_range_succ,add_mul]
    set E := 2^S.Q.k*(1+s)^2*(1+s)^S.Z.n
    have x0 : |u-v| ≤ x := by rw [abs_le]; constructor <;> linarith
    have E0 : 0 ≤ E := by positivity
    have one : y (i+1)*S.column s p l*(2^S.Z.p*(1+s)^S.Z.n) ≤
        S.cap (i+1)*(x+S.s5 l*E) := by
      rw [mul_assoc]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul hy ?_ (abs_nonneg _) (Nat.cast_nonneg _)
      calc _ = |(S.column s p l*(2^S.Z.p*(1+s)^S.Z.n)-(u-v))+(u-v)| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add q x0)
        _ = _ := by ring
    push_cast
    linarith

theorem span_sound (o : Ok S) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true)
    (hp : ∀ i < 1105, Frame.Near S.Z s S.Z.bias S.Z.s1 (S.A i) (p i) (S.g i)) {y : ℕ → ℝ}
    (hy : ∀ j, |y j| ≤ S.cap j) : ∀ {n i a e b f : ℕ},
    Charge S cols s p y i a e → S.span cols n i a e b f = true → Charge S cols s p y (i+n) b f
  | 0,_,a,e,b,f,c,h => by
    have h : (Nat.beq a b && Nat.beq e f) = true := h
    rw [Bool.and_eq_true] at h
    rw [← Nat.eq_of_beq_eq_true h.1,← Nat.eq_of_beq_eq_true h.2]; exact c
  | n+1,i,a,e,b,f,c,h => by
    have h : S.step cols i a e (fun a e => force (Nat.succ i) fun i => S.span cols n i a e b f) =
      true := h
    obtain ⟨a',e',c',h⟩ := step_sound o hs hw hp c (hy i) h
    rw [force_eq] at h
    rw [show i+(n+1) = i+1+n by omega]
    exact span_sound o hs hw hp hy c' h

/-- The final sign. -/
theorem verdict (o : Ok S) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true)
    (hp : ∀ i < 1105, Frame.Near S.Z s S.Z.bias S.Z.s1 (S.A i) (p i) (S.g i)) {y : ℕ → ℝ}
    (y0 : y 0 = 1) {a e : ℕ} (c : Charge S cols s p y 602 a e) (h : S.last cols a e = true) :
    ∑ j ∈ range 602, y j*S.column s p (cols j) < 0 := by
  simp only [last,open_eq,force_eq,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨u,v,hu,hv,q⟩ := column_words o hs hw hp h1 h2
  obtain ⟨-,w,hv',sum⟩ := c
  set l := cols 0
  set x := e+S.s5 l+1 with hx
  have X : Val s S.Z.base (2^S.Q.k*2^(S.Z.n+2)) S.cost (2^S.Q.k*(1+s)^(S.Z.n+2)) := by
    have := (Val.nat (s := s) (B := S.Z.base) (2^S.Q.k)).mul
      (((Val.nat (s := s) (B := S.Z.base) 1).add Val.var).pow (S.Z.n+2))
    rw [o.cost]; exact_mod_cast this
  have r : (602-1)*(4096*(S.lanes*2^S.k)) ≤ S.all :=
    (Nat.mul_le_mul_right _ (by norm_num)).trans o.room
  have total := (hu.add hv').add ((Val.nat (s := s) (B := S.Z.base) x).mul X)
  have key := o.Z.least_le hs (by exact_mod_cast total) hv h4 (by
    change _ ≤ 16*S.all; have := Nat.mul_le_mul_right 1 h3; omega)
  have E : 2^S.Q.k*(1+s)^2*(1+s)^S.Z.n = 2^S.Q.k*(1+s)^(S.Z.n+2) := by rw [pow_add]; ring
  rw [E] at q sum
  have pos : 0 < 2^S.Q.k*(1+s)^(S.Z.n+2) := by positivity
  have q := (abs_le.mp q).2
  rw [sum_range_succ',y0,one_mul]
  by_contra bad
  have := mul_nonneg (not_lt.mp bad) (by positivity : 0 ≤ 2^S.Z.p*(1+s)^S.Z.n)
  rw [add_mul] at this
  rw [hx] at key; push_cast at key
  nlinarith

end Sheet

#print axioms Sheet.span_sound
#print axioms Sheet.verdict
end Erdos1020.LowLine
