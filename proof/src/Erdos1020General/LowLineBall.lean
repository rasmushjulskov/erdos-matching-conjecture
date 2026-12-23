import Erdos1020General.LowLineLanes

/-! Words that approximate real functions. A word `a` with bias `h` stands for
`x` with error `e` when `x*2^p*(1+s)^n` and the value of `a-h` differ by at most
`e*(1+s)^n`. One product check serves products, inverses and coefficients. -/

namespace Erdos1020.LowLine
open Polynomial RankThree

variable {s x y δ : ℝ} {B c c' d n p k w l h h' i a b z : ℕ} {e f X Y ρ : ℝ}

/-- Evaluate the argument once before it is substituted. -/
def force {α : Type} (a : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun k _ => f (k+1)) a

@[simp] theorem force_eq {α : Type} (a : ℕ) (f : ℕ → α) : force a f = f a := by
  cases a <;> rfl

/-- All constants of one line. Every field is a literal, tied to its meaning by `Ok`. -/
structure Frame where
  w : ℕ                 -- bits of a lane
  n : ℕ                 -- degree of an entry
  p : ℕ                 -- binary scale
  k : ℕ                 -- bits used by a lane of an entry
  j : ℕ                 -- bits used by a lane of a numerator
  q : ℕ                 -- bits used by a lane of a product
  one : ℕ               -- (1+B)^n
  unit : ℕ              -- 2^p (1+B)^n
  pair : ℕ              -- 2^p (1+B)^(2n)
  bias : ℕ              -- bias of an entry
  high : ℕ              -- bias of a numerator
  size : ℕ              -- 2^(w(n+1))
  room : ℕ              -- 2^(w(2n+3))
  ma : ℕ                -- masks
  mb : ℕ
  mc : ℕ

namespace Frame

abbrev base (Z : Frame) : ℕ := 2^Z.w
/-- Coefficient sums of an entry and of a numerator. -/
abbrev s1 (Z : Frame) : ℕ := (Z.n+1)*2^Z.k
abbrev s2 (Z : Frame) : ℕ := (Z.n+1)*2^Z.j

def ok (Z : Frame) : Bool :=
  Nat.ble Z.k Z.j && Nat.ble Z.j Z.w && Nat.ble Z.q Z.w && Nat.ble (2^(Z.p+Z.n)) Z.s1 &&
  Nat.beq Z.one ((1+2^Z.w)^Z.n) && Nat.beq Z.unit (2^Z.p*Z.one) && Nat.beq Z.pair (Z.unit*Z.one) &&
  Nat.beq Z.size (2^(Z.w*(Z.n+1))) && Nat.beq Z.room (2^(Z.w*(2*Z.n+3))) &&
  Nat.beq Z.ma (mask Z.w Z.k (Z.n+1)) && Nat.beq Z.mb (mask Z.w Z.j (Z.n+1)) &&
  Nat.beq Z.mc (mask Z.w Z.q (2*Z.n+3)) &&
  (Nat.blt Z.bias Z.size && Nat.beq (Nat.land Z.bias Z.ma) 0) &&
  (Nat.blt Z.high Z.size && Nat.beq (Nat.land Z.high Z.mb) 0) &&
  Nat.blt (16*(Z.s2*Z.s1)+(2*Z.n+3)*2^Z.q) (2^Z.w)

/-- The facts behind the literals. -/
structure Ok (Z : Frame) : Prop where
  kj : Z.k ≤ Z.j
  jw : Z.j ≤ Z.w
  qw : Z.q ≤ Z.w
  sum : 2^(Z.p+Z.n) ≤ Z.s1
  one : Z.one = (1+2^Z.w)^Z.n
  unit : Z.unit = 2^Z.p*Z.one
  pair : Z.pair = Z.unit*Z.one
  size : Z.size = 2^(Z.w*(Z.n+1))
  room : Z.room = 2^(Z.w*(2*Z.n+3))
  ma : Z.ma = mask Z.w Z.k (Z.n+1)
  mb : Z.mb = mask Z.w Z.j (Z.n+1)
  mc : Z.mc = mask Z.w Z.q (2*Z.n+3)
  bias : Z.bias < Z.size ∧ Z.bias &&& Z.ma = 0
  high : Z.high < Z.size ∧ Z.high &&& Z.mb = 0
  fits : 16*(Z.s2*Z.s1)+(2*Z.n+3)*2^Z.q < 2^Z.w

theorem ok_iff {Z : Frame} (h : Z.ok = true) : Ok Z := by
  simp only [ok,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩,h14⟩,h15⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩

variable {Z : Frame}

theorem Ok.cd (o : Ok Z) : Z.s1 ≤ Z.s2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) o.kj)

theorem Ok.one_val (o : Ok Z) (s : ℝ) : Val s Z.base (2^Z.n) (Z.one:ℕ) ((1+s)^Z.n) := by
  have := ((Val.nat (s := s) (B := Z.base) 1).add Val.var).pow Z.n
  rw [o.one]; exact_mod_cast this

theorem Ok.unit_val (o : Ok Z) (s : ℝ) :
    Val s Z.base (2^(Z.p+Z.n)) (Z.unit:ℕ) (2^Z.p*(1+s)^Z.n) := by
  have := (Val.nat (s := s) (B := Z.base) (2^Z.p)).mul (o.one_val s)
  rw [o.unit,pow_add]; exact_mod_cast this

theorem Ok.pair_val (o : Ok Z) (s : ℝ) :
    Val s Z.base (2^(Z.p+Z.n)*2^Z.n) (Z.pair:ℕ) (2^Z.p*(1+s)^Z.n*(1+s)^Z.n) := by
  have := (o.unit_val s).mul (o.one_val s)
  rw [o.pair]; exact_mod_cast this

/-- Lane tests for entries, numerators and products. -/
def small (Z : Frame) (a : ℕ) : Bool := Nat.blt a Z.size && Nat.beq (Nat.land a Z.ma) 0
def medium (Z : Frame) (a : ℕ) : Bool := Nat.blt a Z.size && Nat.beq (Nat.land a Z.mb) 0
def tame (Z : Frame) (a : ℕ) : Bool := Nat.blt a Z.room && Nat.beq (Nat.land a Z.mc) 0

theorem lanes_val (hk : k ≤ w) (lt : a < 2^(w*l)) (m : a &&& mask w k l = 0) :
    Val s (2^w) (l*2^k) a (real s w l a) := (word s lt).weaken (lanes_sum hk l a m)

theorem Ok.small_val (o : Ok Z) (t : Z.small a = true) :
    Val s Z.base Z.s1 a (real s Z.w (Z.n+1) a) := by
  simp only [small,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at t
  exact lanes_val (o.kj.trans o.jw) (o.size ▸ t.1) (o.ma ▸ t.2)

theorem Ok.medium_val (o : Ok Z) (t : Z.medium a = true) :
    Val s Z.base Z.s2 a (real s Z.w (Z.n+1) a) := by
  simp only [medium,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at t
  exact lanes_val o.jw (o.size ▸ t.1) (o.mb ▸ t.2)

theorem Ok.bias_val (o : Ok Z) (s : ℝ) : Val s Z.base Z.s1 Z.bias (real s Z.w (Z.n+1) Z.bias) :=
  lanes_val (o.kj.trans o.jw) (o.size ▸ o.bias.1) (o.ma ▸ o.bias.2)

theorem Ok.high_val (o : Ok Z) (s : ℝ) : Val s Z.base Z.s2 Z.high (real s Z.w (Z.n+1) Z.high) :=
  lanes_val o.jw (o.size ▸ o.high.1) (o.mb ▸ o.high.2)

theorem Ok.tame_nonneg (o : Ok Z) (hs : 0 ≤ s) {t c : ℕ} (v : Val s Z.base c t x)
    (h : Z.tame t = true) (hc : c ≤ 16*(Z.s2*Z.s1)) : 0 ≤ x := by
  simp only [tame,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  exact v.nonneg hs o.qw (o.room ▸ h.1) (o.mc ▸ h.2)
    (lt_of_le_of_lt (Nat.add_le_add_right hc _) o.fits)

/-- The difference `u-v` has nonnegative lanes. -/
def least (Z : Frame) (v u : ℕ) : Bool := Nat.ble v u && Z.tame (u-v)

theorem Ok.least_le (o : Ok Z) (hs : 0 ≤ s) {u v c d : ℕ} (hv : Val s Z.base c v x)
    (hu : Val s Z.base d u y) (h : Z.least v u = true) (hc : d+c ≤ 16*(Z.s2*Z.s1)) : x ≤ y := by
  simp only [least,Bool.and_eq_true,Nat.ble_eq] at h
  have q := hu.sub hv
  rw [← Nat.cast_sub h.1] at q
  exact sub_nonneg.mp (o.tame_nonneg hs q h.2 hc)

/-- The word `a` of bias `h` stands for `x` with error `e`. -/
def Near (Z : Frame) (s : ℝ) (h c a : ℕ) (x e : ℝ) : Prop :=
  ∃ u v, Val s Z.base c a u ∧ Val s Z.base c h v ∧
    |x*(2^Z.p*(1+s)^Z.n) - (u-v)| ≤ e*(1+s)^Z.n

theorem Near.weaken (a : Near Z s h c i x e) (l : e ≤ f) (hs : 0 ≤ s) : Near Z s h c i x f := by
  obtain ⟨u,v,hu,hv,q⟩ := a
  exact ⟨u,v,hu,hv,q.trans (mul_le_mul_of_nonneg_right l (by positivity))⟩

/-- `(a-h)(b-h')` and `unit*(z-bias)` differ by at most `r*pair` in every lane. -/
def mulOk (Z : Frame) (r h h' a b z : ℕ) : Bool :=
  force (a*b+h*h'+Z.unit*Z.bias) fun u => force (h*b+a*h'+Z.unit*z) fun v =>
    force (r*Z.pair) fun t => Z.least v (u+t) && Z.least u (v+t)

theorem Ok.mul_sound (o : Ok Z) (hs : 0 ≤ s) {r : ℕ} {u v u' v' t t' : ℝ}
    (ha : Val s Z.base Z.s2 a u) (hh : Val s Z.base Z.s2 h v)
    (hb : Val s Z.base Z.s1 b u') (hh' : Val s Z.base Z.s1 h' v')
    (hz : Val s Z.base Z.s1 z t) (hb' : Val s Z.base Z.s1 Z.bias t') (hr : r*2^Z.n ≤ Z.s2)
    (m : Z.mulOk r h h' a b z = true) :
    |(u-v)*(u'-v') - 2^Z.p*(1+s)^Z.n*(t-t')| ≤ r*(2^Z.p*(1+s)^Z.n*(1+s)^Z.n) := by
  simp only [mulOk,force_eq,Bool.and_eq_true] at m
  have F := (o.unit_val s).weaken o.sum
  have U := ((ha.mul hb).add (hh.mul hh')).add (F.mul hb')
  have V := ((hh.mul hb).add (ha.mul hh')).add (F.mul hz)
  have T := (Val.nat (s := s) (B := Z.base) r).mul (o.pair_val s)
  have cc : Z.s1*Z.s1 ≤ Z.s2*Z.s1 := Nat.mul_le_mul_right _ o.cd
  have ct : r*(2^(Z.p+Z.n)*2^Z.n) ≤ Z.s2*Z.s1 := by
    calc _ = r*2^Z.n*2^(Z.p+Z.n) := by ring
      _ ≤ _ := Nat.mul_le_mul hr o.sum
  have one := o.least_le hs (by exact_mod_cast V) (by exact_mod_cast U.add T) m.1 (by omega)
  have two := o.least_le hs (by exact_mod_cast U) (by exact_mod_cast V.add T) m.2 (by omega)
  push_cast at one two
  rw [abs_le]
  constructor <;> linarith

end Frame

/-- Error of a product of two approximations. -/
theorem product_error {q E x y a b z e f X Y δ ρ : ℝ} (hq : 0 < q) (hE : 0 < E) (e0 : 0 ≤ e)
    (ha : |x*(q*E)-a| ≤ e*E) (hb : |y*(q*E)-b| ≤ f*E) (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (hf : e*f ≤ δ*q) (hz : |a*b-q*E*z| ≤ ρ*(q*E*E)) :
    |x*y*(q*E)-z| ≤ (e*Y+f*X+δ+ρ)*E := by
  have S : 0 < q*E := mul_pos hq hE
  have X0 := (abs_nonneg x).trans hx
  have hx' : |x*(q*E)| ≤ X*(q*E) := by
    rw [abs_mul,abs_of_pos S]; exact mul_le_mul_of_nonneg_right hx S.le
  have hy' : |y*(q*E)| ≤ Y*(q*E) := by
    rw [abs_mul,abs_of_pos S]; exact mul_le_mul_of_nonneg_right hy S.le
  have key : (q*E)*|x*y*(q*E)-z| ≤ (q*E)*((e*Y+f*X+δ+ρ)*E) := by
    calc _ = |(x*(q*E))*(y*(q*E)-b) + (x*(q*E)-a)*(y*(q*E)) +
            -((x*(q*E)-a)*(y*(q*E)-b)) + (a*b-q*E*z)| := by
          rw [← abs_of_pos S,← abs_mul,abs_of_pos S]; congr 1; ring
      _ ≤ |(x*(q*E))*(y*(q*E)-b)| + |(x*(q*E)-a)*(y*(q*E))| +
            |(x*(q*E)-a)*(y*(q*E)-b)| + |a*b-q*E*z| := by
          rw [← abs_neg ((x*(q*E)-a)*(y*(q*E)-b))]
          exact (abs_add_le _ _).trans (add_le_add (abs_add_three _ _ _) le_rfl)
      _ ≤ X*(q*E)*(f*E) + e*E*(Y*(q*E)) + e*E*(f*E) + ρ*(q*E*E) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) hz
        · rw [abs_mul]; exact mul_le_mul hx' hb (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul ha hy' (abs_nonneg _) (by positivity)
        · rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
      _ ≤ X*(q*E)*(f*E) + e*E*(Y*(q*E)) + δ*q*(E*E) + ρ*(q*E*E) := by
        have := mul_le_mul_of_nonneg_right hf (mul_pos hE hE).le
        linarith
      _ = _ := by ring
  exact le_of_mul_le_mul_left key S

/-- Error of an inverse, without a lower bound for the denominator. -/
theorem inverse_error {q E g G I c ν ρ : ℝ} (hq : 0 < q) (hE : 0 < E) (_ : 0 ≤ c)
    (hg : |g*(q*E)-G| ≤ c*E) (hI : |I| ≤ ν*(q*E)) (small : 2*(ρ+c*ν) ≤ q)
    (hz : |I*G-q*E*(q*E)| ≤ ρ*(q*E*E)) :
    g ≠ 0 ∧ |g⁻¹*(q*E)-I| ≤ 2*ν*(ρ+c*ν)*E := by
  have S : 0 < q*E := mul_pos hq hE
  have n0 : 0 ≤ ν := by
    by_contra h
    have := (abs_nonneg I).trans hI
    nlinarith [mul_pos (neg_pos.mpr (not_le.mp h)) S]
  have key : (q*E)*|q*E-g*I| ≤ (q*E)*((ρ+c*ν)*E) := by
    calc _ = |-(I*G-q*E*(q*E)) + -(I*(g*(q*E)-G))| := by
          rw [← abs_of_pos S,← abs_mul,abs_of_pos S]; congr 1; ring
      _ ≤ |I*G-q*E*(q*E)| + |I*(g*(q*E)-G)| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_neg,abs_neg]
      _ ≤ ρ*(q*E*E) + ν*(q*E)*(c*E) := by
        refine add_le_add hz ?_
        rw [abs_mul]; exact mul_le_mul hI hg (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have r := le_of_mul_le_mul_left key S
  have half : q*E/2 ≤ |g*I| := by
    have a : |q*E| ≤ |q*E-g*I| + |g*I| := by
      calc |q*E| = |(q*E-g*I)+g*I| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_pos S] at a
    nlinarith [mul_le_mul_of_nonneg_right small hE.le]
  have g0 : g ≠ 0 := by rintro rfl; rw [zero_mul,abs_zero] at half; linarith
  have gi : |g⁻¹| ≤ 2*ν := by
    have pg : 0 < |g| := abs_pos.mpr g0
    rw [abs_inv,inv_le_iff_one_le_mul₀ pg]
    rw [abs_mul] at half
    have := mul_le_mul_of_nonneg_left hI pg.le
    have : q*E/2 ≤ |g| * ν*(q*E) := by nlinarith
    have : 1/2 ≤ |g| * ν := by
      by_contra h
      nlinarith [mul_pos (sub_pos.mpr (not_le.mp h)) S]
    linarith
  refine ⟨g0,?_⟩
  calc |g⁻¹*(q*E)-I| = |g⁻¹| * |q*E-g*I| := by
        rw [← abs_mul]; congr 1; field_simp
    _ ≤ 2*ν*((ρ+c*ν)*E) := mul_le_mul gi r (abs_nonneg _) (by positivity)
    _ = _ := by ring

namespace Frame
variable {Z : Frame}

theorem Near.mul (o : Ok Z) (hs : 0 ≤ s) {r : ℕ} (e0 : 0 ≤ e) (ha : Near Z s h Z.s2 a x e)
    (hb : Near Z s Z.bias Z.s1 b y f) (hx : |x| ≤ X) (hy : |y| ≤ Y) (hf : e*f ≤ δ*2^Z.p)
    (hr : r*2^Z.n ≤ Z.s2) (t : Z.small z = true) (m : Z.mulOk r h Z.bias a b z = true) :
    Near Z s Z.bias Z.s1 z (x*y) (e*Y+f*X+δ+r) := by
  obtain ⟨u,v,hu,hv,q⟩ := ha
  obtain ⟨u',v',hu',hv',q'⟩ := hb
  have hz := o.small_val (s := s) t
  exact ⟨_,_,hz,hv',product_error (by positivity) (by positivity) e0 q q' hx hy hf
    (o.mul_sound hs hu hv hu' hv' hz hv' hr m)⟩

/-- The absolute value of a word is at most `t (1+s)^n`. -/
def boundOk (Z : Frame) (t a : ℕ) : Bool :=
  force (t*Z.one) fun u => Z.least Z.bias (a+u) && Z.least a (Z.bias+u)

theorem Ok.bound_sound (o : Ok Z) (hs : 0 ≤ s) {t : ℕ} {u v : ℝ} (hu : Val s Z.base Z.s1 a u)
    (hv : Val s Z.base Z.s1 Z.bias v) (ht : t*2^Z.n ≤ Z.s2) (m : Z.boundOk t a = true) :
    |u-v| ≤ t*(1+s)^Z.n := by
  simp only [boundOk,force_eq,Bool.and_eq_true] at m
  have T := ((Val.nat (s := s) (B := Z.base) t).mul (o.one_val s)).weaken ht
  have p : 1 ≤ Z.s1 := (Nat.two_pow_pos (Z.p+Z.n)).trans_le o.sum
  have dd : Z.s2 ≤ Z.s2*Z.s1 := Nat.le_mul_of_pos_right _ p
  have cd := o.cd
  have one := o.least_le hs hv (by exact_mod_cast hu.add T) m.1 (by omega)
  have two := o.least_le hs hu (by exact_mod_cast hv.add T) m.2 (by omega)
  rw [abs_le]; constructor <;> linarith

/-- A checked word bounds the number it stands for. -/
theorem Near.abs_le (o : Ok Z) (hs : 0 ≤ s) {t ν : ℕ} (ha : Near Z s Z.bias Z.s1 a x e)
    (ht : t*2^Z.n ≤ Z.s2) (m : Z.boundOk t a = true) (h : t+e ≤ ν*2^Z.p) : |x| ≤ ν := by
  obtain ⟨u,v,hu,hv,q⟩ := ha
  have b := o.bound_sound hs hu hv ht m
  have E : 0 < (1+s)^Z.n := by positivity
  have S : (0:ℝ) < 2^Z.p*(1+s)^Z.n := by positivity
  refine le_of_mul_le_mul_right ?_ S
  calc |x| * (2^Z.p*(1+s)^Z.n) = |x*(2^Z.p*(1+s)^Z.n)| := by rw [abs_mul,abs_of_pos S]
    _ = |(x*(2^Z.p*(1+s)^Z.n)-(u-v)) + (u-v)| := by congr 1; ring
    _ ≤ e*(1+s)^Z.n + t*(1+s)^Z.n := (abs_add_le _ _).trans (add_le_add q b)
    _ = (t+e)*(1+s)^Z.n := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h E.le

/-- The word of the number one. -/
theorem Ok.near_one (o : Ok Z) (h : Nat.beq a (Z.unit+Z.bias) = true) (t : Z.small a = true) :
    Near Z s Z.bias Z.s1 a 1 0 := by
  have hu := o.small_val (s := s) t
  have b := o.bias_val s
  refine ⟨_,_,hu,b,?_⟩
  have F := (o.unit_val s).weaken o.sum
  have w := F.add b
  have e : ((Z.unit:ℕ):ℤ)+(Z.bias:ℕ) = (a:ℕ) := by rw [Nat.beq_eq.mp h]; push_cast; rfl
  rw [e] at w
  have p : 1 ≤ Z.s1 := (Nat.two_pow_pos (Z.p+Z.n)).trans_le o.sum
  have := w.unique hu (by
    have := o.fits
    have cc : Z.s1 ≤ Z.s2*Z.s1 := Nat.le_mul_of_pos_left _ (p.trans o.cd)
    have : 0 < 2^Z.q := Nat.two_pow_pos _
    change _ < 2^Z.w
    omega)
  rw [← this]; simp

/-- A word for the inverse of a number, checked against the word of the number. -/
theorem Near.inv (o : Ok Z) (hs : 0 ≤ s) {r t ν : ℕ} (e0 : 0 ≤ e) (hg : Near Z s h Z.s2 a x e)
    (hr : r*2^Z.n ≤ Z.s2) (hi : Z.small i = true) (hz : Z.small z = true)
    (one : Nat.beq z (Z.unit+Z.bias) = true) (m : Z.mulOk r h Z.bias a i z = true)
    (ht : t*2^Z.n ≤ Z.s2) (b : Z.boundOk t i = true) (tn : t ≤ ν*2^Z.p)
    (small : 2*(r+e*ν) ≤ 2^Z.p) :
    x ≠ 0 ∧ Near Z s Z.bias Z.s1 i x⁻¹ (2*ν*(r+e*ν)) := by
  obtain ⟨u,v,hu,hv,q⟩ := hg
  have I := o.small_val (s := s) hi
  have H := o.bias_val s
  have O := o.near_one (s := s) one hz
  obtain ⟨u',v',hu',hv',q'⟩ := O
  have E : 0 < (1+s)^Z.n := by positivity
  have d := o.mul_sound hs hu hv I H hu' hv' hr m
  have e1 : u'-v' = 2^Z.p*(1+s)^Z.n := by
    rw [zero_mul,one_mul] at q'
    exact (sub_eq_zero.mp (abs_nonpos_iff.mp q')).symm
  rw [e1,mul_comm (u-v)] at d
  have B := o.bound_sound hs I H ht b
  have B' : |real s Z.w (Z.n+1) i - real s Z.w (Z.n+1) Z.bias| ≤ ν*(2^Z.p*(1+s)^Z.n) := by
    refine B.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast tn) E.le
  obtain ⟨g0,r⟩ := inverse_error (by positivity) E e0 q B' small d
  exact ⟨g0,_,_,I,H,r⟩

end Frame

#print axioms Frame.Near.mul
#print axioms Frame.Near.abs_le
#print axioms Frame.Near.inv
end Erdos1020.LowLine
