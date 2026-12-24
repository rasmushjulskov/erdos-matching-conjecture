import Erdos1020General.LowLineScore

/-! The sum over the columns when a multiplier bound can exceed 4,096. At the
matching parameter three it reaches 112,159. The definitions and proofs are those of
`LowLineScore`, with the limit 131,072 and the matching assumption `room`. -/

open Finset
namespace Erdos1020.LowLine.Sheet
open RankThree Symbolic
variable (S : Sheet) (cols : ℕ → List Bunch)

noncomputable def wideStep (i a e : ℕ) (f : ℕ → ℕ → Bool) : Bool :=
  (cols i).all (fun b => Nat.blt b.id 1105) && S.open_ (cols i) fun u v d x =>
    force (S.guess u v) fun t => Nat.ble d 1024 && Nat.ble (S.cap i) 131072 &&
      (Nat.blt t S.Z.room && Nat.beq (Nat.land t S.mask) 0) &&
      S.Z.least u (v+t) && S.Z.least v (u+t) &&
      force (a+S.cap i*t) fun a => force (e+S.cap i*x) fun e => f a e

/-- Columns `i` to `i+n-1` turn the charge `a,e` into `b,f`. -/
noncomputable def wideSpan (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ a e b f => Nat.beq a b && Nat.beq e f)
    (fun _ go i a e b f => S.wideStep cols i a e fun a e => force (Nat.succ i) fun i => go i a e b f) n

variable {S cols} {s : ℝ} {p : ℕ → ℝ}

/-- The charge of columns `1` to `i-1`. -/
def Wide (S : Sheet) (cols : ℕ → List Bunch) (s : ℝ) (p y : ℕ → ℝ) (i a e : ℕ) : Prop :=
  1 ≤ i ∧ ∃ v, Val s S.Z.base ((i-1)*(131072*(S.lanes*2^S.k))) a v ∧
    (∑ j ∈ range (i-1), y (j+1)*S.column s p (cols (j+1)))*(2^S.Z.p*(1+s)^S.Z.n) ≤
      v + e*(2^S.Q.k*(1+s)^2*(1+s)^S.Z.n)

theorem Wide.start (S : Sheet) (cols : ℕ → List Bunch) (s : ℝ) (p y : ℕ → ℝ) :
    Wide S cols s p y 1 0 0 := ⟨le_rfl,0,by simpa using Val.nat (s := s) (B := S.Z.base) 0,by simp⟩

theorem wide_step (o : Ok S) (room : 602*(131072*(S.lanes*2^S.k)) ≤ S.all) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true)
    (hp : ∀ i < 1105, Frame.Near S.Z s S.Z.bias S.Z.s1 (S.A i) (p i) (S.g i)) {y : ℕ → ℝ}
    {i a e : ℕ} {f : ℕ → ℕ → Bool} (c : Wide S cols s p y i a e) (hy : |y i| ≤ S.cap i)
    (h : S.wideStep cols i a e f = true) : ∃ b x, Wide S cols s p y (i+1) b x ∧ f b x = true := by
  simp only [wideStep,open_eq,force_eq,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] at h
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

theorem wide_span (o : Ok S) (room : 602*(131072*(S.lanes*2^S.k)) ≤ S.all) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true)
    (hp : ∀ i < 1105, Frame.Near S.Z s S.Z.bias S.Z.s1 (S.A i) (p i) (S.g i)) {y : ℕ → ℝ}
    (hy : ∀ j, |y j| ≤ S.cap j) : ∀ {n i a e b f : ℕ},
    Wide S cols s p y i a e → S.wideSpan cols n i a e b f = true → Wide S cols s p y (i+n) b f
  | 0,_,a,e,b,f,c,h => by
    have h : (Nat.beq a b && Nat.beq e f) = true := h
    rw [Bool.and_eq_true] at h
    rw [← Nat.eq_of_beq_eq_true h.1,← Nat.eq_of_beq_eq_true h.2]; exact c
  | n+1,i,a,e,b,f,c,h => by
    have h : S.wideStep cols i a e (fun a e => force (Nat.succ i) fun i => S.wideSpan cols n i a e b f) =
      true := h
    obtain ⟨a',e',c',h⟩ := wide_step o room hs hw hp c (hy i) h
    rw [force_eq] at h
    rw [show i+(n+1) = i+1+n by omega]
    exact wide_span o room hs hw hp hy c' h

/-- The final sign. -/
theorem wide_verdict (o : Ok S) (room : 602*(131072*(S.lanes*2^S.k)) ≤ S.all) (hs : 0 ≤ s) (hw : ∀ i, S.Q.fits (S.W i) = true)
    (hp : ∀ i < 1105, Frame.Near S.Z s S.Z.bias S.Z.s1 (S.A i) (p i) (S.g i)) {y : ℕ → ℝ}
    (y0 : y 0 = 1) {a e : ℕ} (c : Wide S cols s p y 602 a e) (h : S.last cols a e = true) :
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
  have r : (602-1)*(131072*(S.lanes*2^S.k)) ≤ S.all :=
    (Nat.mul_le_mul_right _ (by norm_num)).trans room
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

#print axioms wide_span
#print axioms wide_verdict
end Erdos1020.LowLine.Sheet
