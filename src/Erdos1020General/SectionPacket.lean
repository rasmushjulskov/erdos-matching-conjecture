import Erdos1020General.SectionNorm

/-! Reduction of the far-region comparison to real scalars. The values
of the lower density, test mean and slack mean are fixed by the score line. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

open Traces
variable {M T : Row n}

def densityG (k r : ℕ) (e : ℝ) := upWeight (k+1) r + lowWeight (k+1) r * e
def densityH (k r : ℕ) (e : ℝ) := upWeight (k+1) r * (1-e)
def meanT (k r : ℕ) (e : ℝ) := upWeight k r +
  (lowWeight k r-lowWeight (k+1) r)*(1-e)
def meanU (n k r : ℕ) (e : ℝ) := -(lowWeight k r-lowWeight (k+1) r)*(1-e) /
  (rate n r*lowWeight (k+1) r)

structure Numbers where
  e : ℝ
  last : ℝ
  v : ℝ
  D : ℝ
  m : ℝ
  p : ℝ
  vj : ℝ
  j2 : ℝ
  jz : ℝ

def ceiling (k r : ℕ) (e : ℝ) :=
  let b := lowWeight (k+1) r
  let B := lowWeight k r
  (b*(1-b)+(B-b)^2*e-B^2*saving k r (densityH k r e))*(1-e)

structure Necessary (n k r : ℕ) (s : Numbers) : Prop where
  normal : eMin (k+1) r + 3/10 ≤ s.e
  open_end : s.e < 1
  last0 : 0 ≤ s.last
  last1 : s.last ≤ densityH k r s.e
  p0 : 0 ≤ s.p
  d0 : 0 ≤ s.D
  j0 : 0 ≤ s.j2
  variance : lowWeight (k+1) r ^ 2 * (s.v+s.D) ≤ ceiling k r s.e
  total : s.m + upWeight k r * s.p ≤
    lowWeight (k+1) r * (s.v+xParam k^2*s.D) + meanT k r s.e * meanU n k r s.e
  low : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
    Lower n k r (densityG k r s.e) (densityH k r s.e) s.last w s.e
      (meanU n k r s.e) s.m s.p s.j2
  high : Upper n k r s.e (meanU n k r s.e) s.m s.p s.D s.vj s.jz
  mixed : Mid n k r (densityH k r s.e) s.e (meanU n k r s.e) s.p s.D s.vj
  norm : Norm k r (densityH k r s.e) s.e s.j2 s.jz

theorem variance_bound (f : Frame k r M T) (p : OnLine (k+1) r G H) :
    lowWeight (k+1) r ^ 2 * (energy k r G H + higherLoss k r G H) ≤
      ceiling k r (excess r G H) := by
  have hr := f.hr
  have h := mul_le_mul_of_nonneg_left (defect_lower f.hm hr f.ground p) (sq_nonneg (lowWeight k r))
  rw [p.densities.2] at h
  rw [mul_add,cost_scale f,scaled_energy f.hm (by omega) f.within,
    T_square (by omega) f.within.le p]
  dsimp only [ceiling,densityH]
  linarith only [h]

theorem reduce (f : Frame k r M T) (hk : 3 ≤ k) (ls : LSStatement k r)
    (p : OnLine (k+1) r G H) (lo : eMin (k+1) r + 3/10 ≤ excess r G H)
    (hi : excess r G H < 1) :
    ∃ s, Necessary n k r s := by
  let V := gapField r G H
  let U := slack k r G H
  let W := nested (r-1) H
  let J := D r V
  have l := whole f.hm f.hr f.ground ls p
  have u := square f ls p
  have m := mid f hk p
  have z := norm f p
  have t := total_limit f hk G H
  simp only [p.densities.1,p.densities.2,p.slack_mean f.within.le,
    p.test_average f.within.le] at l u m z t
  obtain ⟨q,hq,hq',test⟩ := l
  exact ⟨⟨excess r G H,q,energy k r G H,higherLoss k r G H,ip r W U,ip r V U,
      ip r V (tail k r G H),ip r J J,ip r J (prod k r G H)⟩,
    lo,hi,hq,hq',pay_nonneg f ls p.toPair,cost_pos f G H,nonneg _ _,
    variance_bound f p,t,test,u,m,z⟩

def Finish (n k r : ℕ) : Prop := ∀ s, ¬ Necessary n k r s

theorem far (f : Frame k r M T) (hk : 3 ≤ k) (ls : LSStatement k r)
    (p : OnLine (k+1) r G H) (lo : eMin (k+1) r + 3/10 ≤ excess r G H)
    (hi : excess r G H < 1) (checked : Finish n k r) : False := by
  obtain ⟨s,h⟩ := reduce f hk ls p lo hi
  exact checked _ h

#print axioms variance_bound
#print axioms reduce
#print axioms far
end Erdos1020.Slice.Ordered.Sections
