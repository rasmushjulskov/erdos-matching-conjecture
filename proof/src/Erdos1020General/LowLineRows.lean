import Erdos1020General.LowLineInputs

/-! The five inputs of a line with a fixed rank. The matching parameter is
`m = 792(1+s)/(33+8s)`, which runs from 24 at `s = 0` to the excluded limit 99.
Every input is one ratio of explicit polynomials in `s`. -/

open Finset
namespace Erdos1020.LowLine
open RankThree Slice Slice.Parameters Symbolic

variable {s M E : ℝ} {Z : Frame} {a b c d k m n r t u : ℕ}

/-- `∏ (c(a+bs) + i(33+8s))` for `i < n`. -/
def rise (B c a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => rise B c a b n*((c*a+33*n)+(c*b+8*n)*B)

noncomputable def rises (M E : ℝ) (c n : ℕ) : ℝ := ∏ i ∈ range n, ((c:ℝ)*M+i*E)

theorem rise_val (s : ℝ) (B c a b : ℕ) {k : ℕ} (h : c*(a+b)+41*n ≤ k) :
    Val s B (k^n) (rise B c a b n : ℕ) (rises (a+b*s) (33+8*s) c n) := by
  have go : ∀ j ≤ n, Val s B (k^j) (rise B c a b j : ℕ) (rises (a+b*s) (33+8*s) c j) := by
    intro j
    induction j with
    | zero => intro _; simpa [rise,rises] using Val.nat (s := s) (B := B) 1
    | succ j ih =>
      intro hj
      have l : c*a+33*j+(c*b+8*j)*1 ≤ k := by
        have : c*(a+b) = c*a+c*b := by ring
        omega
      have one := ((Val.nat (s := s) (B := B) (c*a+33*j)).add
        ((Val.nat (s := s) (B := B) (c*b+8*j)).mul Val.var)).weaken l
      have := (ih (by omega)).mul one
      rw [rise,rises,prod_range_succ,pow_succ]
      have e : (c:ℝ)*(a+b*s)+j*(33+8*s) = ((c*a+33*j:ℕ):ℝ)+((c*b+8*j:ℕ):ℝ)*s := by push_cast; ring
      rw [e]; change Val s B _ _ (rises _ _ c j * _); exact_mod_cast this
  exact go n le_rfl

theorem rises_pos (hc : 1 ≤ c) (hM : 0 < M) (hE : 0 < E) : 0 < rises M E c n :=
  prod_pos fun i _ => by
    have : (1:ℝ) ≤ c := by exact_mod_cast hc
    positivity

/-- The weight of the lower layer as a ratio of two products, at `n = M/E`. -/
theorem row_ratio (hn : 1 ≤ n) (hd : 1 ≤ d) (hM : 0 < M) (hE : 0 < E) (h : (n:ℝ)*E = M) :
    0 < rises M E (d+1) (d+1)*d - rises M E d (d+1) ∧
    lowWeight (n+1) (d+1) = rises M E d (d+1)*d /
      (rises M E (d+1) (d+1)*d - rises M E d (d+1)) := by
  have D : (1:ℝ) ≤ d := by exact_mod_cast hd
  have P := rises_pos (n := d+1) (by omega : 1 ≤ d+1) hM hE
  have f : failure (n+1) (d+1) = rises M E d (d+1)/rises M E (d+1) (d+1) := by
    rw [← fixed_rank hn (by omega),varyingRows,rises,rises,← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    have N : (1:ℝ) ≤ n := by exact_mod_cast hn
    have x : (0:ℝ) < ((d+1:ℕ):ℝ)*n+i := by push_cast; positivity
    have y : ((d+1:ℕ):ℝ)+i*(1/(n:ℝ)) = (((d+1:ℕ):ℝ)*n+i)/n := by field_simp
    rw [reciprocal,y,← h]
    have z : ((d+1:ℕ):ℝ)*(n*E)+i*E = (((d+1:ℕ):ℝ)*n+i)*E := by ring
    rw [z]; field_simp; push_cast; ring
  have w := weight_eq (show 2 ≤ n+1 by omega) (show 2 ≤ d+1 by omega)
  have p := den_pos (show 2 ≤ n+1 by omega) (show 2 ≤ d+1 by omega)
  set q := rises M E d (d+1)
  set p' := rises M E (d+1) (d+1)
  have e : Slice.Parameters.den (reciprocal (d+1)) (failure (n+1) (d+1)) = (p'*d-q)/(p'*d) := by
    have y : 1-reciprocal (d+1) = d/(d+1) := by rw [reciprocal]; push_cast; field_simp; ring
    rw [Slice.Parameters.den,y,f,reciprocal]; push_cast; field_simp
  rw [e] at p
  have pd : 0 < p'*d := by positivity
  have pos : 0 < p'*d-q := by
    have := mul_pos p pd
    rwa [div_mul_cancel₀ _ pd.ne'] at this
  refine ⟨pos,?_⟩
  rw [← w,weight,e,f]
  field_simp

/-- The checks on the five words of a fixed rank `d+1`. -/
def rowsOk (Z : Frame) (W : Wide) (T : ℕ → ℕ) (d c t u : ℕ) : Bool :=
  W.ok && Nat.ble 2 d && Nat.ble (3168*(d*d)*(((d+1)*1625)^(d+1)*((d+1)*1625)^(d+1))) c &&
  Nat.ble (t*2^Z.n) Z.s2 && Nat.ble (t+u) (2^Z.p) && Z.boundOk t (T 5) &&
  ratioOk Z W u c (33+8*W.base) (792+792*W.base) 0 (T 1) && ratioOk Z W u c 1 (d+1) 0 (T 2) &&
  force (rise W.base d 792 792 (d+1)) fun q => force (rise W.base (d+1) 792 792 (d+1)) fun p =>
  force (rise W.base d 759 784 (d+1)) fun q' => force (rise W.base (d+1) 759 784 (d+1)) fun p' =>
    ratioOk Z W u c (q*d) (p*d) q (T 3) && ratioOk Z W u c (q'*d) (p'*d) q' (T 4) &&
    Nat.ble (q*p') (q'*p) &&
    ratioOk Z W u c ((792+792*W.base)*(d*d)*(q'*p-q*p'))
      ((33+8*W.base)*(p'*d*(p*d)+q'*q)) ((33+8*W.base)*(p'*d*q+q'*(p*d))) (T 5)

theorem row_inputs {W : Wide} {T : ℕ → ℕ} (o : Frame.Ok Z) (hs : 0 ≤ s) (hm : 2 ≤ m)
    (h : (m:ℝ)*(33+8*s) = 792+792*s) (ok : rowsOk Z W T d c t u = true) :
    (∀ j < 5, Frame.Near Z s Z.bias Z.s1 (T (j+1)) (coord (target (exactInputs m (d+1))) j) u) ∧
      ∀ j < 5, |coord (target (exactInputs m (d+1))) j| ≤ 1 := by
  simp only [rowsOk,force_eq,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨w,hd⟩,hc⟩,t1⟩,t2⟩,a7⟩,a1⟩,a2⟩,⟨⟨a3,a4⟩,le⟩,a5⟩ := ok
  have D : (2:ℝ) ≤ d := by exact_mod_cast hd
  have M2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hE : 0 < 33+8*s := by linarith
  have hM : 0 < 792+792*s := by linarith
  -- sizes
  set K := (d+1)*1625 with hK
  set C := K^(d+1) with hC
  have C1 : 1 ≤ C := Nat.one_le_pow _ _ (by omega)
  have CC : C ≤ C*C := Nat.le_mul_of_pos_right _ C1
  have dd : 4 ≤ d*d := Nat.mul_le_mul hd hd
  have dl : d ≤ d*d := Nat.le_mul_of_pos_right _ (by omega)
  have X : 4 ≤ d*d*(C*C) := le_trans dd (Nat.le_mul_of_pos_right _ (by omega))
  have hc' : 3168*(d*d*(C*C)) ≤ c := by rw [← mul_assoc]; exact hc
  have cd : C*d ≤ d*d*(C*C) := by rw [mul_comm]; exact Nat.mul_le_mul dl CC
  have c0 : C ≤ d*d*(C*C) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) cd
  have cr : d+1 ≤ d*d*(C*C) := by
    have : d*1 ≤ d*d*(C*C) := by
      exact Nat.mul_le_mul dl (by omega)
    have : d+1 ≤ d*d := by nlinarith
    exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  -- the polynomials
  have V : Val s W.base 1584 (792+792*W.base : ℕ) (792+792*s) := by
    exact_mod_cast (Val.nat (s := s) (B := W.base) 792).add ((Val.nat (s := s) (B := W.base) 792).mul Val.var)
  have U : Val s W.base 41 (33+8*W.base : ℕ) (33+8*s) := by
    exact_mod_cast (Val.nat (s := s) (B := W.base) 33).add ((Val.nat (s := s) (B := W.base) 8).mul Val.var)
  have one := (Val.nat (s := s) (B := W.base) 1)
  have N := (Val.nat (s := s) (B := W.base) d)
  have zero : Val s W.base c (0:ℕ) (0:ℝ) := by
    simpa using (Val.nat (s := s) (B := W.base) 0).weaken (Nat.zero_le c)
  have q := rise_val (n := d+1) (k := K) s W.base d 792 792 (by omega)
  have p := rise_val (n := d+1) (k := K) s W.base (d+1) 792 792 (by omega)
  have q' := rise_val (n := d+1) (k := K) s W.base d 759 784 (by omega)
  have p' := rise_val (n := d+1) (k := K) s W.base (d+1) 759 784 (by omega)
  rw [← hC] at q p q' p'
  have R := row_ratio (n := m) (d := d) (M := 792+792*s) (E := 33+8*s) (by omega) (by omega) hM hE h
  have R' := row_ratio (n := m-1) (d := d) (M := 759+784*s) (E := 33+8*s) (by omega) (by omega)
    (by linarith) hE (by push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; linear_combination h)
  rw [Nat.sub_add_cancel (by omega)] at R'
  push_cast at q p q' p'
  set qr := rises (792+792*s) (33+8*s) d (d+1)
  set pr := rises (792+792*s) (33+8*s) (d+1) (d+1)
  set qs := rises (759+784*s) (33+8*s) d (d+1)
  set ps := rises (759+784*s) (33+8*s) (d+1) (d+1)
  have n1 : Frame.Near Z s Z.bias Z.s1 (T 1) (1/(m:ℝ)) u := by
    have := ratio o w hs (U.weaken (by omega)) (V.weaken (by omega)) zero (by linarith) a1
    have e : (1:ℝ)/m = (33+8*s)/(792+792*s-0) := by
      rw [sub_zero,← h]; field_simp
    rwa [e]
  have n2 : Frame.Near Z s Z.bias Z.s1 (T 2) (1/((d+1:ℕ):ℝ)) u := by
    have := ratio (N := 1) (P := ((d+1:ℕ):ℝ)) (Q := 0) o w hs
      (Val.weaken (by exact_mod_cast one) (by omega : 1 ≤ c))
      ((Val.nat (s := s) (B := W.base) (d+1)).weaken (by omega)) zero (by push_cast; linarith) a2
    rwa [sub_zero] at this
  have n3 : Frame.Near Z s Z.bias Z.s1 (T 3) (lowWeight (m+1) (d+1)) u := by
    rw [R.2]
    exact ratio o w hs (Val.weaken (by exact_mod_cast q.mul N) (by omega))
      (Val.weaken (by exact_mod_cast p.mul N) (by omega)) (q.weaken (by omega)) R.1 a3
  have n4 : Frame.Near Z s Z.bias Z.s1 (T 4) (lowWeight m (d+1)) u := by
    rw [R'.2]
    exact ratio o w hs (Val.weaken (by exact_mod_cast q'.mul N) (by omega))
      (Val.weaken (by exact_mod_cast p'.mul N) (by omega)) (q'.weaken (by omega)) R'.1 a4
  have S := actual_ok hm (show 3 ≤ d+1 by omega)
  have gap : coord (target (exactInputs m (d+1))) 4 = (lowWeight m (d+1)-lowWeight (m+1) (d+1))*m :=
    gap_eq hm (by omega)
  have n5 : Frame.Near Z s Z.bias Z.s1 (T 5) ((lowWeight m (d+1)-lowWeight (m+1) (d+1))*m) u := by
    have num := (V.mul (N.mul N)).mul ((q'.mul p).sub (q.mul p'))
    have P := U.mul (((p'.mul N).mul (p.mul N)).add (q'.mul q))
    have Q := U.mul (((p'.mul N).mul q).add (q'.mul (p.mul N)))
    have split : (33+8*s)*(ps*d*(pr*d)+qs*qr)-(33+8*s)*(ps*d*qr+qs*(pr*d)) =
        (33+8*s)*((ps*d-qs)*(pr*d-qr)) := by ring
    have pos := mul_pos hE (mul_pos R'.1 R.1)
    have A : C*d*(C*d) = d*d*(C*C) := by ring
    have A1 : C*d*C ≤ d*d*(C*C) := by
      rw [show C*d*C = d*(C*C) by ring]; exact Nat.mul_le_mul_right _ dl
    have A2 : C*C ≤ d*d*(C*C) := Nat.le_mul_of_pos_left _ (by omega)
    have A3 : 1584*(d*d)*(C*C+C*C) = 3168*(d*d*(C*C)) := by ring
    have A4 : C*(C*d) = C*d*C := by ring
    have near := ratio o w hs (N := (792+792*s)*(d*d)*(qs*pr-qr*ps))
      (Val.weaken (by rw [Nat.cast_mul,Nat.cast_sub le]; exact_mod_cast num) (by omega))
      (Val.weaken (by exact_mod_cast P) (by rw [A]; omega))
      (Val.weaken (by exact_mod_cast Q) (by rw [A4]; omega)) (by rw [split]; exact pos) a5
    have e : (lowWeight m (d+1)-lowWeight (m+1) (d+1))*m = (792+792*s)*(d*d)*(qs*pr-qr*ps)/
        ((33+8*s)*(ps*d*(pr*d)+qs*qr)-(33+8*s)*(ps*d*qr+qs*(pr*d))) := by
      have r1 := R.1.ne'
      have r2 := R'.1.ne'
      rw [split,R.2,R'.2,← h,div_sub_div _ _ r2 r1]
      field_simp
      ring
    rwa [e]
  have unit : ∀ {x : ℝ}, Slice.Traces.Moments.Wire.Inside x → |x| ≤ 1 := fun h => by
    rw [abs_of_pos h.1]; exact h.2.le
  have recip : ∀ {x : ℝ}, 1 ≤ x → |1/x| ≤ 1 := fun h => by
    rw [abs_of_nonneg (by positivity)]; exact (div_le_one (by linarith)).mpr h
  have g1 : |(lowWeight m (d+1)-lowWeight (m+1) (d+1))*m| ≤ 1 := by
    have := n5.abs_le o hs (ν := 1) t1 a7 (by rw [Nat.cast_one,one_mul]; exact_mod_cast t2)
    simpa using this
  constructor
  · intro j hj
    interval_cases j
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · rw [gap]; exact n5
  · intro j hj
    interval_cases j
    · exact recip (by linarith)
    · exact recip (by push_cast; linarith)
    · exact unit S.b
    · exact unit S.B
    · rw [gap]; exact g1

#print axioms rise_val
#print axioms row_ratio
#print axioms row_inputs
end Erdos1020.LowLine
