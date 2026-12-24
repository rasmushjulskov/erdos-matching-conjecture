import Erdos1020General.NodeMoments

/-! The complete lower estimate of the income of the price. All errors are given by the energies and three label bounds. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {p : Data} {c s t a b : ℝ}

structure Sampling (p : Data) (m r : ℕ) (G : Family n) (H : Row n → ℝ) (c s t : ℝ) : Prop where
  label : ∀ i, |label m r G H i| ≤ c
  s0 : 0 ≤ s
  t0 : 0 ≤ t
  cube : sums m r 3 G H ≤ p.κ*sums m r 2 G H
  second : (c^2-sums m r 2 G H/n)*lowEnergy m r G H ≤ s^2
  third : ip (r-1) (centre (r-1) (field m r G H p.κ)) (centre (r-1) (field m r G H p.κ)) ≤ t^2

def width (p : Data) := p.d+max p.κ 0

def momentCharge (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) (c s t : ℝ) :=
  share m r*(p.T k 0*(width p*(s/2+share m r*lowEnergy m r G H)+
    (t/2+3*drift m r c*(((r-1:ℕ):ℝ)/n*sums m r 2 G H)+
      share m r*lowEnergy m r G H*(|p.κ|+2*drift m r c))))

def linearCharge (p : Data) (k m r n : ℕ) (a b : ℝ) :=
  xParam m*(inclusion m r*p.beta k 0)*diffScale m r*(a/2+rate n r*b)

variable (q : Scene m r M T G H)
include q

theorem jump_cap (h : ∀ i, |label m r G H i| ≤ c) (hy : Y ∈ space (r-1) (Fin n))
    (hx : X ∈ space r (Fin n)) (sub : Y ∈ layer (r-1) X) :
    |jump m r G H X Y| ≤ c+drift m r c := by
  have hr := q.f.hr
  obtain ⟨i,out,rfl⟩ := difference_one (by omega) hx sub
  rw [jump_label q.f hy (mem_compl.mpr out)]
  exact (abs_add_le _ _).trans (add_le_add (h i) (lift_cap q.f h hy))

theorem moment_total (z : Match p m r G H) (k : ℕ) (d : Sampling p m r G H c s t) :
    -momentCharge p k m r G H c s t ≤ ip (r-1) H (moments p k m r G H) := by
  have hr := q.f.hr
  have hn := q.f.within
  let A := fun Y => H Y*(p.A k (Low.Z m r G H Y)-p.beta k (Low.Z m r G H Y))
  let B := fun Y => H Y*p.T k (Low.Z m r G H Y)
  have T0 := p.Tpos k (le_refl (0:ℝ))
  have w0 : 0 < width p := add_pos_of_pos_of_nonneg p.dp (le_max_right _ _)
  have ha : ∀ Y ∈ space (r-1) (Fin n),
      -p.d*p.T k 0 ≤ A Y ∧ A Y ≤ -p.d*p.T k 0+width p*p.T k 0 := by
    intro Y hy
    have u := q.o.range Y
    have m0 : 0 ≤ max p.κ 0*p.T k 0 := mul_nonneg (le_max_right _ _) T0.le
    have d0 := mul_nonneg p.dp.le T0.le
    unfold A width
    rcases u.1.eq_or_lt with e|e
    · rw [← e,zero_mul]
      constructor <;> linarith only [m0,d0]
    have v := p.valid k _ (parent0 q hy e)
    constructor
    · have i := mul_le_mul_of_nonneg_left v.left e.le
      linarith only [i,mul_nonneg (sub_nonneg.mpr u.2) d0]
    · have i := mul_le_mul_of_nonneg_left v.right e.le
      linarith only [i,mul_nonneg (sub_nonneg.mpr u.2) m0]
  have hb : ∀ Y ∈ space (r-1) (Fin n), 0 ≤ B Y ∧ B Y ≤ p.T k 0 := by
    intro Y hy
    have u := q.o.range Y
    unfold B
    rcases u.1.eq_or_lt with e|e
    · rw [← e,zero_mul]
      exact ⟨le_rfl,T0.le⟩
    have v := p.valid k _ (parent0 q hy e)
    exact ⟨mul_nonneg e.le v.t0,(mul_le_of_le_one_left v.t0 u.2).trans v.t⟩
  have i := second_pair q.f (mul_pos w0 T0) d.s0 ha
    ((square_spread (by omega) (by omega) d.label).trans d.second)
  have j := third_pair q.f T0 d.t0 d.label d.cube hb d.third
  have e : ip (r-1) H (moments p k m r G H) =
      ip (r-1) A (fun Y => pow m r 2 G H Y-(1-inclusion m r)*energy m r G H)-
      ip (r-1) B (fun Y => pow m r 3 G H Y-p.κ*pow m r 2 G H Y) := by
    unfold ip dot
    rw [← avg_sub]
    refine avg_congr fun Y _ => ?_
    unfold moments A B
    rw [z.j,z.v]
    ring
  rw [e]
  unfold momentCharge
  linear_combination i+j

theorem linear_total (k : ℕ) (d : Costs m r G H a b) :
    -linearCharge p k m r n a b ≤ mean (r-1) (fun Y => H Y*(inclusion m r*
      p.beta k (Low.Z m r G H Y)*(diffScale m r*corr m r G H Y-energy m r G H))) := by
  have hr := q.f.hr
  have b0 := p.beta_pos k (le_refl (0:ℝ))
  let W := fun Y => H Y*p.beta k (Low.Z m r G H Y)/p.beta k 0
  have pos (Y) (h : 0 < W Y) : 0 < H Y := by
    apply lt_of_le_of_ne (q.o.range Y).1
    intro e
    simp [W,← e] at h
  have pw : Probability (r-1) W := by
    intro Y hy
    have u := q.o.range Y
    unfold W
    rcases u.1.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_div]
      exact ⟨le_rfl,zero_le_one⟩
    have v := p.valid k _ (parent0 q hy e)
    exact ⟨div_nonneg (mul_nonneg e.le v.beta0) b0.le,
      (div_le_one b0).mpr ((mul_le_of_le_one_left v.beta0 u.2).trans v.beta)⟩
  have hb : 0 ≤ 2*upWeight m r-1 := by
    have h := Weights.upper (by have := q.hm; omega : 4 ≤ m) (by omega : 2 ≤ r)
    unfold upWeight
    linarith only [h]
  have i := first_error q.f q.o.toPair hb d pw
  have j := second_error q.f d (u_neg q.f q.o) pw
    (fun Y hy h => parent0 q hy (pos Y h))
  have v0 : 0 ≤ energy m r G H := (nonneg _ _).trans (L_sq q.f G H).le
  have l0 := (incl_pos q.f.hm hr).le
  have s1 := diff_one q.f.hm hr
  have xr := mul_nonneg (x_pos q.f.hm).le (rate_pos (by omega) q.f.within).le
  have e : inclusion m r*p.beta k 0*diffScale m r*
      (ip (r-1) (Low.projected m r G H) W-xParam m*rate n r*
        ip (r-1) (linear m r G H) (lastProduct m r G H W)) ≤
      mean (r-1) (fun Y => H Y*(inclusion m r*
      p.beta k (Low.Z m r G H Y)*(diffScale m r*corr m r G H Y-energy m r G H))) := by
    unfold ip dot mean
    rw [← avg_mul_left,← avg_sub,← avg_mul_left]
    apply avg_mono
    intro Y hy
    have w : p.beta k 0*W Y = H Y*p.beta k (Low.Z m r G H Y) := mul_div_cancel₀ _ b0.ne'
    have y : 0 ≤ W Y := (pw Y hy).1
    have t := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg l0 b0.le) y)
      (sub_nonneg.mpr s1)) v0
    unfold lastProduct corr Low.projected
    linear_combination t+inclusion m r*(diffScale m r*(energy m r G H+
      K r univ (prod m r G H) Y-xParam m*rate n r*linear m r G H Y*Low.Z m r G H Y)-
        energy m r G H)*w
  apply le_trans _ e
  have c0 : 0 ≤ inclusion m r*p.beta k 0*diffScale m r :=
    mul_nonneg (mul_nonneg l0 b0.le) (zero_le_one.trans s1)
  have f := mul_le_mul_of_nonneg_left (sub_le_sub i (mul_le_mul_of_nonneg_left j xr)) c0
  exact le_trans (le_of_eq (by unfold linearCharge; ring)) f

#print axioms jump_cap
#print axioms moment_total
#print axioms linear_total
end Erdos1020.Slice.Traces.Peak.Nodes
