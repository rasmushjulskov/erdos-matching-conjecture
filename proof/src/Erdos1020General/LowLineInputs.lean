import Erdos1020General.LowLineAgree
import Erdos1020General.LowLineGram
import Erdos1020General.ParamLine
import Erdos1020General.SymbolInput

/-! The five inputs of a line. Four are ratios of explicit polynomials in the free
parameter, compared with their words at one much larger base. The fifth is a
difference of two of them. -/

open Finset
namespace Erdos1020.LowLine
open RankThree Slice Slice.Parameters Symbolic

variable {s u : ℝ} {Z : Frame} {G c d f n a k m r T e : ℕ} {x y N P Q : ℝ}

/-- `|num/(p-q)|` is known up to `e` once two words with nonnegative lanes certify it. -/
structure Wide where
  w : ℕ
  k : ℕ
  l : ℕ
  mask : ℕ

namespace Wide

abbrev base (W : Wide) : ℕ := 2^W.w

def ok (W : Wide) : Bool := Nat.ble W.k W.w && Nat.beq W.mask (LowLine.mask W.w W.k W.l)
def tame (W : Wide) (t : ℕ) : Bool := Nat.blt t (2^(W.w*W.l)) && Nat.beq (Nat.land t W.mask) 0
def least (W : Wide) (v u : ℕ) : Bool := Nat.ble v u && W.tame (u-v)

variable {W : Wide}

theorem least_le (o : W.ok = true) (hs : 0 ≤ s) {u v c d : ℕ} (hv : Val s W.base c v x)
    (hu : Val s W.base d u y) (h : W.least v u = true) (hc : d+c+W.l*2^W.k < 2^W.w) : x ≤ y := by
  simp only [ok,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at o
  simp only [least,tame,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] at h
  have q := hu.sub hv
  rw [← Nat.cast_sub h.1] at q
  exact sub_nonneg.mp (q.nonneg hs o.1 h.2.1 (o.2 ▸ h.2.2) hc)

end Wide

/-- The two sides of the comparison of `num/(p-q)` with a word. -/
def ratioOk (Z : Frame) (W : Wide) (e c num p q T : ℕ) : Bool :=
  force (spread Z.w (Z.n+1) T W.base) fun t => force (spread Z.w (Z.n+1) Z.bias W.base) fun h =>
  force ((1+W.base)^Z.n) fun one => force (num*(2^Z.p*one)+h*p+t*q) fun u =>
  force (t*p+h*q) fun v => force (e*one*p) fun x => force (e*one*q) fun y =>
    Z.small T && W.least (v+y) (u+x) && W.least (u+y) (v+x) &&
      Nat.blt (2*(c*(2^(Z.p+Z.n))+4*(Z.s1*c)+2*(e*2^Z.n*c))+W.l*2^W.k) (2^W.w)

theorem ratio {W : Wide} (o : Frame.Ok Z) (w : W.ok = true) (hs : 0 ≤ s) {num p q : ℕ}
    (hn : Val s W.base c num N) (hp : Val s W.base c p P) (hq : Val s W.base c q Q) (pos : 0 < P-Q)
    (h : ratioOk Z W e c num p q T = true) : Frame.Near Z s Z.bias Z.s1 T (N/(P-Q)) e := by
  simp only [ratioOk,force_eq,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have t1 := h1
  simp only [Frame.small,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at t1
  have t : Val s W.base Z.s1 _ _ := spread_val s W.base Z.w (Z.n+1) T
    (lanes_sum (o.kj.trans o.jw) (Z.n+1) T (o.ma ▸ t1.2))
  have b : Val s W.base Z.s1 _ _ := spread_val s W.base Z.w (Z.n+1) Z.bias
    (lanes_sum (o.kj.trans o.jw) (Z.n+1) Z.bias (o.ma ▸ o.bias.2))
  have one : Val s W.base (2^Z.n) ((1+W.base)^Z.n : ℕ) ((1+s)^Z.n) := by
    have := ((Val.nat (s := s) (B := W.base) 1).add Val.var).pow Z.n
    exact_mod_cast this
  have F := (Val.nat (s := s) (B := W.base) (2^Z.p)).mul one
  have E := (Val.nat (s := s) (B := W.base) e).mul one
  have U := ((hn.mul F).add (b.mul hp)).add (t.mul hq)
  have V := (t.mul hp).add (b.mul hq)
  have X := E.mul hp
  have Y := E.mul hq
  have room : ∀ a b, a ≤ c*(2^(Z.p+Z.n))+4*(Z.s1*c)+2*(e*2^Z.n*c) →
      b ≤ c*(2^(Z.p+Z.n))+4*(Z.s1*c)+2*(e*2^Z.n*c) → a+b+W.l*2^W.k < 2^W.w := by
    intro a b x y; omega
  have pw : c*(2^Z.p*2^Z.n) = c*2^(Z.p+Z.n) := by rw [pow_add]
  have i1 := Wide.least_le w hs (by exact_mod_cast V.add Y) (by exact_mod_cast U.add X) h2
    (room _ _ (by omega) (by omega))
  have i2 := Wide.least_le w hs (by exact_mod_cast U.add Y) (by exact_mod_cast V.add X) h3
    (room _ _ (by omega) (by omega))
  push_cast at i1 i2
  refine ⟨_,_,o.small_val h1,o.bias_val s,?_⟩
  have key : |N*(2^Z.p*(1+s)^Z.n)-(real s Z.w (Z.n+1) T-real s Z.w (Z.n+1) Z.bias)*(P-Q)| ≤
      e*(1+s)^Z.n*(P-Q) := by
    rw [abs_le]; constructor <;> nlinarith
  refine le_of_mul_le_mul_right ?_ pos
  refine le_trans (le_of_eq ?_) key
  rw [← abs_of_pos pos,← abs_mul,abs_of_pos pos]
  congr 1; field_simp

/-- `∏ (a r - i)` for `1 ≤ i ≤ n` at `r = 3+3s`. -/
def climb (B a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => climb B a n*((3*a-(n+1))+3*a*B)

noncomputable def climbs (s : ℝ) (a n : ℕ) : ℝ := ∏ i ∈ range n, ((a:ℝ)*(3+3*s)-(i+1))

theorem climb_val (s : ℝ) (B a : ℕ) : ∀ n, n ≤ 3*a →
    Val s B ((6*a)^n) (climb B a n : ℕ) (climbs s a n)
  | 0,_ => by simpa [climb,climbs] using Val.nat (s := s) (B := B) 1
  | n+1,h => by
    have one := (Val.nat (s := s) (B := B) (3*a-(n+1))).add
      ((Val.nat (s := s) (B := B) (3*a)).mul Val.var)
    have := (climb_val s B a n (by omega)).mul (one.weaken (by omega : _ ≤ 6*a))
    rw [climb,climbs,prod_range_succ,pow_succ]
    have e : (a:ℝ)*(3+3*s)-((n:ℝ)+1) = ((3*a-(n+1):ℕ):ℝ)+((3*a:ℕ):ℝ)*s := by
      push_cast [Nat.cast_sub h]; ring
    rw [e]; change Val s B _ _ (climbs s a n * _); exact_mod_cast this

/-- The rank `r = 3+3s` of the line. -/
theorem low_ratio (hk : 2 ≤ k) (hr : 3 ≤ r) (h : (r:ℝ) = 3+3*s) :
    0 < climbs s k (k-1)*(2+3*s) - climbs s (k-1) (k-1) ∧
    lowWeight k r = climbs s (k-1) (k-1)*(2+3*s) /
      (climbs s k (k-1)*(2+3*s) - climbs s (k-1) (k-1)) := by
  have R : (3:ℝ) ≤ r := by exact_mod_cast hr
  have K : (2:ℝ) ≤ k := by exact_mod_cast hk
  have e0 : (2:ℝ)+3*s = r-1 := by linarith
  have r0 : (0:ℝ) < r := by linarith
  have r1 : (0:ℝ) < r-1 := by linarith
  have d0 : 0 < climbs s k (k-1) := prod_pos fun i hi => by
    have hi := mem_range.mp hi
    have : (i:ℝ)+1 ≤ k-1 := by
      have : i+1+1 ≤ k := by omega
      have : (i:ℝ)+1+1 ≤ k := by exact_mod_cast this
      linarith
    rw [← h]; nlinarith
  have rank : varyingRank k (reciprocal r) = climbs s (k-1) (k-1)/climbs s k (k-1) := by
    rw [varyingRank,climbs,climbs,← prod_div_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    have hi' : (i:ℝ)+1 ≤ k-1 := by
      have : i+1+1 ≤ k := by omega
      have : (i:ℝ)+1+1 ≤ k := by exact_mod_cast this
      linarith
    rw [← h]
    have a : (0:ℝ) < k*r-(i+1) := by nlinarith
    have b : (k:ℝ)-(i+1)*(1/r) = (k*r-(i+1))/r := by field_simp
    have c : ((k-1:ℕ):ℝ) = k-1 := by push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; ring
    rw [reciprocal,b,c]
    field_simp
    ring
  have w := bAtY_eq hk (show 2 ≤ r by omega)
  have p := den_pos hk (show 2 ≤ r by omega)
  have y : 1-reciprocal r = (r-1)/r := by rw [reciprocal]; field_simp
  have f : varyingRank k (reciprocal r) = failure k r := by
    have := fixed_marks (m := k-1) (by omega) (show 2 ≤ r by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  rw [← f] at p
  set A := climbs s (k-1) (k-1)
  set D := climbs s k (k-1)
  have dd : Slice.Parameters.den (reciprocal r) (A/D) = (D*(r-1)-A)/(D*(r-1)) := by
    rw [Slice.Parameters.den,y,reciprocal]; field_simp
  rw [rank,dd] at p
  have q : 0 < D*(r-1) := mul_pos d0 r1
  have pos : 0 < D*(r-1)-A := by
    have := mul_pos p q
    rwa [div_mul_cancel₀ _ q.ne'] at this
  rw [e0]
  refine ⟨pos,?_⟩
  rw [← w,bAtY,rank,weight,dd]
  field_simp

/-- The checks on the five words of a fixed matching parameter and every rank from three. -/
def rankOk (Z : Frame) (W : Wide) (T : ℕ → ℕ) (m e c t u : ℕ) : Bool :=
  W.ok && Nat.ble 2 m && Nat.ble (m+1) Z.s2 && Nat.ble ((6*(m+1))^m*5) c && Nat.ble e u && Nat.ble (2*(m*e)) u &&
  Nat.ble (t*2^Z.n) Z.s2 && Nat.ble (t+u) (2^Z.p) &&
  ratioOk Z W u c 1 m 0 (T 1) && ratioOk Z W u c 1 (3+3*W.base) 0 (T 2) &&
  (force (climb W.base m m) fun q => force (climb W.base (m+1) m*(2+3*W.base)) fun p =>
    ratioOk Z W e c (q*(2+3*W.base)) p q (T 3)) &&
  (force (climb W.base (m-1) (m-1)) fun q => force (climb W.base m (m-1)*(2+3*W.base)) fun p =>
    ratioOk Z W e c (q*(2+3*W.base)) p q (T 4)) &&
  Z.small (T 5) && Nat.beq (T 5+m*T 3) (m*T 4+Z.bias) && Z.boundOk t (T 5)

theorem low_near {W : Wide} (o : Frame.Ok Z) (w : W.ok = true) (hs : 0 ≤ s) (hk : 2 ≤ k)
    (hr : 3 ≤ r) (h : (r:ℝ) = 3+3*s) (hc : (6*k)^(k-1)*5 ≤ c)
    (t : ratioOk Z W e c (climb W.base (k-1) (k-1)*(2+3*W.base))
      (climb W.base k (k-1)*(2+3*W.base)) (climb W.base (k-1) (k-1)) T = true) :
    Frame.Near Z s Z.bias Z.s1 T (lowWeight k r) e := by
  obtain ⟨pos,eq⟩ := low_ratio hk hr h
  have l := (Val.nat (s := s) (B := W.base) 2).add ((Val.nat (s := s) (B := W.base) 3).mul Val.var)
  have a := climb_val s W.base (k-1) (k-1) (by omega)
  have b := climb_val s W.base k (k-1) (by omega)
  have le : (6*(k-1))^(k-1) ≤ (6*k)^(k-1) := Nat.pow_le_pow_left (by omega) _
  rw [eq]
  refine ratio o w hs (Val.weaken (by exact_mod_cast a.mul l) (?_))
    (Val.weaken (by exact_mod_cast b.mul l) ?_) (a.weaken ?_) pos t
  · omega
  · omega
  · omega

theorem rank_inputs {W : Wide} {T : ℕ → ℕ} {m e c t u : ℕ} (o : Frame.Ok Z) (hs : 0 ≤ s) (hr : 3 ≤ r)
    (h : (r:ℝ) = 3+3*s) (ok : rankOk Z W T m e c t u = true) :
    (∀ j < 5, Frame.Near Z s Z.bias Z.s1 (T (j+1)) (coord (target (exactInputs m r)) j) u) ∧
      ∀ j < 5, |coord (target (exactInputs m r)) j| ≤ 1 := by
  simp only [rankOk,force_eq,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨w,hm⟩,ms⟩,hc⟩,eu⟩,me⟩,t1⟩,t2⟩,a1⟩,a2⟩,a3⟩,a4⟩,a5⟩,a6⟩,a7⟩ := ok
  have M : (2:ℝ) ≤ m := by exact_mod_cast hm
  have R : (3:ℝ) ≤ r := by exact_mod_cast hr
  have big : 6*(m+1) ≤ (6*(m+1))^m := Nat.le_self_pow (by omega) _
  have c5 : 6 ≤ c := by omega
  have cm : m ≤ c := by omega
  have one := (Val.nat (s := s) (B := W.base) 1)
  have zero : Val s W.base c (0:ℕ) (0:ℝ) := by
    simpa using (Val.nat (s := s) (B := W.base) 0).weaken (Nat.zero_le c)
  have n1 : Frame.Near Z s Z.bias Z.s1 (T 1) (1/(m:ℝ)) u := by
    have := ratio (N := 1) (P := m) (Q := 0) o w hs
      (Val.weaken (by exact_mod_cast one) (by omega : 1 ≤ c))
      ((Val.nat (s := s) (B := W.base) m).weaken cm) zero (by linarith) a1
    rwa [sub_zero] at this
  have n2 : Frame.Near Z s Z.bias Z.s1 (T 2) (1/(r:ℝ)) u := by
    have l := (Val.nat (s := s) (B := W.base) 3).add
      ((Val.nat (s := s) (B := W.base) 3).mul Val.var)
    have := ratio (N := 1) (P := r) (Q := 0) o w hs
      (Val.weaken (by exact_mod_cast one) (by omega : 1 ≤ c))
      (h ▸ Val.weaken (by exact_mod_cast l) (by omega : 3+3*1 ≤ c)) zero (by linarith) a2
    rwa [sub_zero] at this
  have n3 := low_near (k := m+1) o w hs (by omega) hr h (by simpa using hc) (by simpa using a3)
  have n4 := low_near (k := m) o w hs hm hr h (by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hc
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))) a4
  have S := actual_ok hm hr
  have gap : coord (target (exactInputs m r)) 4 = (lowWeight m r-lowWeight (m+1) r)*m :=
    gap_eq hm hr
  have n5 : Frame.Near Z s Z.bias Z.s1 (T 5) ((lowWeight m r-lowWeight (m+1) r)*m) u := by
    obtain ⟨x,hx,p⟩ := n3.at_bias o
    obtain ⟨y,hy,q⟩ := n4.at_bias o
    have hz := o.small_val (s := s) a5
    have E : 0 < (1+s)^Z.n := by positivity
    have H := o.bias_val s
    have eq : real s Z.w (Z.n+1) (T 5) + m*x = m*y + real s Z.w (Z.n+1) Z.bias := by
      have l := hz.add ((Val.nat (s := s) (B := Z.base) m).mul hx)
      have r := ((Val.nat (s := s) (B := Z.base) m).mul hy).add H
      have e : ((T 5:ℕ):ℤ)+(m:ℕ)*(T 3:ℕ) = (m:ℕ)*(T 4:ℕ)+(Z.bias:ℕ) := by exact_mod_cast a6
      rw [e] at l
      refine l.unique r ?_
      have f := o.fits
      have g := Nat.mul_le_mul_right Z.s1 ms
      have : 0 < 2^Z.q := Nat.two_pow_pos _
      change _ < 2^Z.w
      rw [Nat.add_mul,one_mul] at g
      omega
    refine ⟨_,_,hz,H,?_⟩
    have M0 : (0:ℝ) ≤ m := by linarith
    have me' : 2*((m:ℝ)*e) ≤ u := by exact_mod_cast me
    calc _ = |m*(lowWeight m r*(2^Z.p*(1+s)^Z.n)-(y-real s Z.w (Z.n+1) Z.bias)) +
          -(m*(lowWeight (m+1) r*(2^Z.p*(1+s)^Z.n)-(x-real s Z.w (Z.n+1) Z.bias)))| := by
          congr 1; linear_combination -eq
      _ ≤ m*(e*(1+s)^Z.n)+m*(e*(1+s)^Z.n) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul,abs_of_nonneg M0]; exact mul_le_mul_of_nonneg_left q M0
        · rw [abs_neg,abs_mul,abs_of_nonneg M0]; exact mul_le_mul_of_nonneg_left p M0
      _ = 2*((m:ℝ)*e)*(1+s)^Z.n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right me' E.le
  have eu' : (e:ℝ) ≤ u := by exact_mod_cast eu
  have unit : ∀ {x : ℝ}, Slice.Traces.Moments.Wire.Inside x → |x| ≤ 1 := fun h => by
    rw [abs_of_pos h.1]; exact h.2.le
  have recip : ∀ {x : ℝ}, 1 ≤ x → |1/x| ≤ 1 := fun h => by
    rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by linarith)).mpr h
  have g1 : |(lowWeight m r-lowWeight (m+1) r)*m| ≤ 1 := by
    have := n5.abs_le o hs (ν := 1) t1 a7 (by rw [Nat.cast_one,one_mul]; exact_mod_cast t2)
    simpa using this
  constructor
  · intro j hj
    interval_cases j
    · exact n1
    · exact n2
    · exact n3.weaken eu' hs
    · exact n4.weaken eu' hs
    · rw [gap]; exact n5
  · intro j hj
    interval_cases j
    · exact recip (by linarith)
    · exact recip (by linarith)
    · exact unit S.b
    · exact unit S.B
    · rw [gap]; exact g1

#print axioms rank_inputs
#print axioms ratio
#print axioms climb_val
#print axioms low_ratio
end Erdos1020.LowLine
