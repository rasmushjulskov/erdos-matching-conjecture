import Erdos1020General.LowLineBall
import Erdos1020General.SignWitnessPack

/-! Integer linear forms in tabulated powers, and the chain of checks from the
powers to the inverse gates, the denominators and the graph coefficients. -/

namespace Erdos1020.LowLine
open RankThree Slice.SignWitness
variable {s e : ℝ} {Z : Frame} {T : ℕ → ℕ} {val : ℕ → ℝ}

/-- Read a table whose leaves hold several entries of `bits` bits. -/
noncomputable def look (bits : ℕ) (t : Pack.Tree) : ℕ → ℕ :=
  Pack.Tree.rec (motive := fun _ => ℕ → ℕ)
    (fun x i => Nat.mod (Nat.shiftRight x (Nat.mul i bits)) (Nat.pow 2 bits))
    (fun k _ _ l r i => Bool.rec (force (Nat.sub i k) r) (l i) (Nat.blt i k)) t

/-- A table of small numbers, 64 bits each. -/
def small64 (x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul i 64)) (Nat.pow 2 64)

def small16 (x i : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul i 16)) (Nat.pow 2 16)

/-- A linear form: indices of powers with positive or negative coefficients. -/
inductive Form where
  | nil
  | pos (k c : ℕ) (l : Form)
  | neg (k c : ℕ) (l : Form)

namespace Form

noncomputable def value (val : ℕ → ℝ) : Form → ℝ
  | nil => 0
  | pos k c l => c*val k + l.value val
  | neg k c l => -(c*val k) + l.value val

def cnt : Form → ℕ
  | nil => 0
  | pos _ c l => c + l.cnt
  | neg _ c l => c + l.cnt

/-- Negative coefficients use the reflected word, so all terms are natural numbers. -/
def tot (T : ℕ → ℕ) (two : ℕ) : Form → ℕ
  | nil => 0
  | pos k c l => c*T k + l.tot T two
  | neg k c l => c*(two-T k) + l.tot T two

def Within (n : ℕ) : Form → Prop
  | nil => True
  | pos k _ l => k < n ∧ l.Within n
  | neg k _ l => k < n ∧ l.Within n

/-- Accumulate `tot` and `cnt`, evaluating after every term. -/
noncomputable def run {α : Type} (T : ℕ → ℕ) (two : ℕ) (l : Form) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  Form.rec (motive := fun _ => ℕ → ℕ → (ℕ → ℕ → α) → α) (fun S C f => f S C)
    (fun k c _ go S C f => force (Nat.add S (Nat.mul c (T k))) fun S =>
      force (Nat.add C c) fun C => go S C f)
    (fun k c _ go S C f => force (Nat.add S (Nat.mul c (Nat.sub two (T k)))) fun S =>
      force (Nat.add C c) fun C => go S C f) l

/-- Read `n` terms from one word: 11 bits of index, one sign bit, 32 bits of coefficient. -/
def unpack : ℕ → ℕ → Form
  | 0, _ => nil
  | n+1, x => force (Nat.mod x (Nat.pow 2 44)) fun y =>
      Bool.rec (neg (Nat.mod y 2048) (Nat.shiftRight y 12) (unpack n (Nat.shiftRight x 44)))
        (pos (Nat.mod y 2048) (Nat.shiftRight y 12) (unpack n (Nat.shiftRight x 44)))
        (Nat.beq (Nat.mod (Nat.shiftRight y 11) 2) 0)

theorem run_eq {α : Type} (T : ℕ → ℕ) (two : ℕ) (f : ℕ → ℕ → α) :
    ∀ (l : Form) (S C : ℕ), l.run T two S C f = f (S+l.tot T two) (C+l.cnt)
  | nil,_,_ => rfl
  | pos k c l,S,C => by
    rw [tot,cnt,← Nat.add_assoc,← Nat.add_assoc,← run_eq T two f l]
    simp only [run,force_eq]; rfl
  | neg k c l,S,C => by
    rw [tot,cnt,← Nat.add_assoc,← Nat.add_assoc,← run_eq T two f l]
    simp only [run,force_eq]; rfl

theorem abs_value {n : ℕ} (h : ∀ k < n, |val k| ≤ 1) : ∀ l : Form, l.Within n →
    |l.value val| ≤ l.cnt
  | nil,_ => by simp [value,cnt]
  | pos k c l,w => by
    have := abs_value h l w.2
    have a := mul_le_mul_of_nonneg_left (h k w.1) (Nat.cast_nonneg (α := ℝ) c)
    rw [value,cnt]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ this)
    rw [abs_mul,Nat.abs_cast]; simpa using a
  | neg k c l,w => by
    have := abs_value h l w.2
    have a := mul_le_mul_of_nonneg_left (h k w.1) (Nat.cast_nonneg (α := ℝ) c)
    rw [value,cnt]; push_cast
    refine (abs_add_le _ _).trans (add_le_add ?_ this)
    rw [abs_neg,abs_mul,Nat.abs_cast]; simpa using a

end Form

namespace Frame

/-- The first `n` words approximate `val` with error `e`, and all values are at most one. -/
structure Powers (Z : Frame) (s : ℝ) (n : ℕ) (T : ℕ → ℕ) (val : ℕ → ℝ) (e : ℝ) : Prop where
  near : ∀ k < n, Near Z s Z.bias Z.s1 (T k) (val k) e
  one : ∀ k < n, |val k| ≤ 1
  low : ∀ k < n, T k ≤ 2*Z.bias

theorem Near.at_bias (o : Ok Z) {a : ℕ} {x : ℝ} (h : Near Z s Z.bias Z.s1 a x e) :
    ∃ u, Val s Z.base Z.s1 a u ∧
      |x*(2^Z.p*(1+s)^Z.n) - (u-real s Z.w (Z.n+1) Z.bias)| ≤ e*(1+s)^Z.n := by
  obtain ⟨u,v,hu,hv,q⟩ := h
  have b := o.bias_val s
  have p : 1 ≤ Z.s1 := (Nat.two_pow_pos (Z.p+Z.n)).trans_le o.sum
  have := hv.unique b (by
    have := o.fits
    have cc : Z.s1 ≤ Z.s2*Z.s1 := Nat.le_mul_of_pos_left _ (p.trans o.cd)
    have : 0 < 2^Z.q := Nat.two_pow_pos _
    change _ < 2^Z.w
    omega)
  exact ⟨u,hu,this ▸ q⟩

theorem Powers.total {n : ℕ} (o : Ok Z) (P : Powers Z s n T val e) : ∀ l : Form, l.Within n →
    ∃ u, Val s Z.base (l.cnt*(3*Z.s1)) (l.tot T (2*Z.bias) : ℕ) u ∧
      |l.value val*(2^Z.p*(1+s)^Z.n) - (u-l.cnt*real s Z.w (Z.n+1) Z.bias)| ≤
        l.cnt*(e*(1+s)^Z.n)
  | .nil,_ => ⟨0,(by simpa [Form.tot,Form.cnt] using Val.nat (s := s) (B := Z.base) 0),
      by simp [Form.value,Form.cnt]⟩
  | .pos k c l,w => by
    obtain ⟨u,hu,q⟩ := Powers.total o P l w.2
    obtain ⟨v,hv,r⟩ := (P.near k w.1).at_bias o
    refine ⟨c*v+u,?_,?_⟩
    · have := (((Val.nat (s := s) (B := Z.base) c).mul hv).weaken
        (Nat.mul_le_mul_left c (show Z.s1 ≤ 3*Z.s1 by omega))).add hu
      rw [Form.tot,Form.cnt,Nat.add_mul]; exact_mod_cast this
    · rw [Form.value,Form.cnt]
      set b := real s Z.w (Z.n+1) Z.bias
      push_cast
      calc _ = |c*(val k*(2^Z.p*(1+s)^Z.n)-(v-b)) +
            (l.value val*(2^Z.p*(1+s)^Z.n) - (u-l.cnt*b))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ c*(e*(1+s)^Z.n) + l.cnt*(e*(1+s)^Z.n) := by
          refine add_le_add ?_ q
          rw [abs_mul,Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)
        _ = _ := by ring
  | .neg k c l,w => by
    obtain ⟨u,hu,q⟩ := Powers.total o P l w.2
    obtain ⟨v,hv,r⟩ := (P.near k w.1).at_bias o
    set b := real s Z.w (Z.n+1) Z.bias with hb
    refine ⟨c*(2*b-v)+u,?_,?_⟩
    · have B := (Val.nat (s := s) (B := Z.base) 2).mul (o.bias_val s)
      have := ((Val.nat (s := s) (B := Z.base) c).mul (B.sub hv)).add hu
      rw [Form.tot,Form.cnt,Nat.add_mul]
      have e : (((c*(2*Z.bias-T k)+l.tot T (2*Z.bias) : ℕ)):ℤ) =
          (c:ℤ)*((2:ℕ)*(Z.bias:ℕ)-(T k:ℕ))+(l.tot T (2*Z.bias) : ℕ) := by
        rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (P.low k w.1)]; push_cast; ring
      rw [e]
      have t : 2*Z.s1+Z.s1 = 3*Z.s1 := by ring
      rw [t] at this
      exact_mod_cast this
    · rw [Form.value,Form.cnt]
      push_cast
      calc _ = |-(c*(val k*(2^Z.p*(1+s)^Z.n)-(v-b))) +
            (l.value val*(2^Z.p*(1+s)^Z.n) - (u-l.cnt*b))| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ c*(e*(1+s)^Z.n) + l.cnt*(e*(1+s)^Z.n) := by
          refine add_le_add ?_ q
          rw [abs_neg,abs_mul,Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left r (Nat.cast_nonneg _)
        _ = _ := by ring

/-- Move the bias of a linear form to the bias of numerators, then continue. -/
noncomputable def numer (Z : Frame) (T : ℕ → ℕ) (two : ℕ) (l : Form) (f : ℕ → ℕ → Bool) : Bool :=
  l.run T two 0 0 fun S C => force (Nat.mul C Z.bias) fun x => force (Nat.add S Z.high) fun y =>
    Nat.ble C (2^40) && Nat.ble x y && force (Nat.sub y x) fun a => Z.medium a && f a C

theorem Powers.numer {n two : ℕ} (o : Ok Z) (P : Powers Z s n T val e) (h40 : 40 ≤ Z.j)
    (ht : two = 2*Z.bias) {l : Form} (w : l.Within n) {f : ℕ → ℕ → Bool}
    (h : Z.numer T two l f = true) :
    ∃ a, f a l.cnt = true ∧ Near Z s Z.high Z.s2 a (l.value val) (l.cnt*e) := by
  subst ht
  simp only [Frame.numer,Form.run_eq,force_eq,Bool.and_eq_true,Nat.ble_eq,Nat.zero_add] at h
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := h
  obtain ⟨u,hu,q⟩ := P.total o l w
  have M := o.medium_val (s := s) h3
  have H := o.high_val s
  refine ⟨_,h4,_,_,M,H,?_⟩
  have L := (hu.add H).sub ((Val.nat (s := s) (B := Z.base) l.cnt).mul (o.bias_val s))
  have ez : ((Nat.sub (Nat.add (l.tot T (2*Z.bias)) Z.high) (Nat.mul l.cnt Z.bias) : ℕ):ℤ) =
      ((l.tot T (2*Z.bias) : ℕ):ℤ)+(Z.high:ℕ)-(l.cnt:ℕ)*(Z.bias:ℕ) := by
    refine (Nat.cast_sub h2).trans ?_
    change ((_+_ : ℕ):ℤ)-((_*_ : ℕ):ℤ) = _
    push_cast; ring
  rw [← ez] at L
  have p : 1 ≤ Z.s1 := (Nat.two_pow_pos (Z.p+Z.n)).trans_le o.sum
  have c1 : l.cnt ≤ Z.s2 := h1.trans ((Nat.pow_le_pow_right (by norm_num) h40).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have := M.unique L (by
    have f := o.fits
    have a1 : l.cnt*Z.s1 ≤ Z.s2*Z.s1 := Nat.mul_le_mul_right _ c1
    have a2 : Z.s2 ≤ Z.s2*Z.s1 := Nat.le_mul_of_pos_right _ p
    have a3 : l.cnt*(3*Z.s1) = 3*(l.cnt*Z.s1) := by ring
    have : 0 < 2^Z.q := Nat.two_pow_pos _
    change _ < 2^Z.w
    omega)
  rw [this]
  calc _ = |l.value val*(2^Z.p*(1+s)^Z.n) - (u-l.cnt*real s Z.w (Z.n+1) Z.bias)| := by
        congr 1; ring
    _ ≤ _ := q
    _ = _ := by ring

/-- One power is the product of two earlier ones. -/
def powerOk (Z : Frame) (r two a b z : ℕ) : Bool :=
  Z.small z && Nat.ble z two && Z.mulOk r Z.bias Z.bias a b z

/-- One inverse gate. The bound of its lanes is `v*2^p-g`. -/
noncomputable def gateOk (Z : Frame) (T : ℕ → ℕ) (two r t unit : ℕ) (l : Form) (i v g : ℕ) : Bool :=
  Z.numer T two l fun a C => Z.small i && Z.mulOk r Z.high Z.bias a i unit &&
    Z.boundOk (v*2^Z.p-g) i && Nat.ble g (v*2^Z.p) &&
    force (r+C*t*v) fun x => Nat.ble (2*x) (2^Z.p) && Nat.ble (2*v*x) g

theorem gate_sound {n two r t unit i v g : ℕ} (o : Ok Z) (hs : 0 ≤ s) (P : Powers Z s n T val t)
    (h40 : 40 ≤ Z.j) (ht : two = 2*Z.bias) (hr : r*2^Z.n ≤ Z.s2) (hv : v*2^Z.p*2^Z.n ≤ Z.s2)
    (one : Nat.beq unit (Z.unit+Z.bias) = true) (hu : Z.small unit = true)
    {l : Form} (w : l.Within n) (h : Z.gateOk T two r t unit l i v g = true) :
    l.value val ≠ 0 ∧ Near Z s Z.bias Z.s1 i (l.value val)⁻¹ g ∧ |(l.value val)⁻¹| ≤ v := by
  obtain ⟨a,h,N⟩ := P.numer o h40 ht w h
  simp only [force_eq,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5,h6⟩ := h
  have hv' : (v*2^Z.p-g)*2^Z.n ≤ Z.s2 := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hv
  have h5 : (2:ℝ)*(r+l.cnt*t*v) ≤ 2^Z.p := by exact_mod_cast h5
  have h6 : (2:ℝ)*v*(r+l.cnt*t*v) ≤ g := by exact_mod_cast h6
  obtain ⟨g0,q⟩ := N.inv o hs (by positivity) hr h1 hu one h2 hv' h3 (Nat.sub_le _ _) h5
  have q := q.weaken h6 hs
  refine ⟨g0,q,q.abs_le o hs hv' h3 ?_⟩
  rw [Nat.cast_sub h4]; push_cast; linarith

/-- One denominator is an earlier one times one inverse gate. -/
def rowOk (Z : Frame) (r i v g d u h z x y : ℕ) : Bool :=
  Z.small z && Z.mulOk r Z.bias Z.bias i d z && Z.boundOk (x*2^Z.p-y) z &&
    Nat.ble y (x*2^Z.p) && Nat.ble (g*h) (g*2^Z.p) && Nat.ble (g*u+h*v+g+r) y

theorem Near.lift (o : Ok Z) {a : ℕ} {x : ℝ} (h : Near Z s Z.bias Z.s1 a x e) :
    Near Z s Z.bias Z.s2 a x e := by
  obtain ⟨u,v,hu,hv,q⟩ := h
  exact ⟨u,v,hu.weaken o.cd,hv.weaken o.cd,q⟩

theorem row_sound {r i v g d u h z x y : ℕ} {a b : ℝ} (o : Ok Z) (hs : 0 ≤ s)
    (hr : r*2^Z.n ≤ Z.s2) (hv : x*2^Z.p*2^Z.n ≤ Z.s2)
    (A : Near Z s Z.bias Z.s1 i a g) (A1 : |a| ≤ v) (D : Near Z s Z.bias Z.s1 d b h)
    (D1 : |b| ≤ u) (ok : Z.rowOk r i v g d u h z x y = true) :
    Near Z s Z.bias Z.s1 z (a*b) y ∧ |a*b| ≤ x := by
  simp only [rowOk,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := ok
  have q := (A.lift o).mul (δ := g) o hs (Nat.cast_nonneg _) D A1 D1 (by exact_mod_cast h5) hr h1 h2
  have q := q.weaken (f := y) (by exact_mod_cast h6) hs
  have hv' : (x*2^Z.p-y)*2^Z.n ≤ Z.s2 := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans hv
  refine ⟨q,q.abs_le o hs hv' h3 ?_⟩
  rw [Nat.cast_sub h4]; push_cast; linarith

/-- One graph coefficient is a linear form times a tabulated denominator. -/
noncomputable def coefOk (Z : Frame) (T : ℕ → ℕ) (two r t : ℕ) (l : Form) (d u h z y : ℕ) : Bool :=
  Z.numer T two l fun a C => Z.small z && Z.mulOk r Z.high Z.bias a d z &&
    force (C*t) fun x => Nat.ble (x*u+h*C+x+r) y

theorem coef_sound {n two r t d u h z y : ℕ} {b : ℝ} (o : Ok Z) (hs : 0 ≤ s)
    (P : Powers Z s n T val t) (h40 : 40 ≤ Z.j) (ht : two = 2*Z.bias) (hr : r*2^Z.n ≤ Z.s2)
    (D : Near Z s Z.bias Z.s1 d b h) (D1 : |b| ≤ u) (hh : h ≤ 2^Z.p)
    {l : Form} (w : l.Within n) (ok : Z.coefOk T two r t l d u h z y = true) :
    Near Z s Z.bias Z.s1 z (l.value val*b) y := by
  obtain ⟨a,ok,N⟩ := P.numer o h40 ht w ok
  simp only [force_eq,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨h1,h2⟩,h3⟩ := ok
  have q := N.mul (δ := l.cnt*t) o hs (by positivity) D (l.abs_value P.one w) D1
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)) hr h1 h2
  exact q.weaken (by exact_mod_cast h3) hs

end Frame

#print axioms Frame.Powers.numer
#print axioms Frame.gate_sound
#print axioms Frame.row_sound
#print axioms Frame.coef_sound
end Erdos1020.LowLine
