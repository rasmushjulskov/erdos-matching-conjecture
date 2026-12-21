import Erdos1020General.SectionBoundary

/-! Complete a square on the missing upper rows and a different square
on the other rows. No sign assumption on the gap of the two fields is needed. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def lost (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (1-ind G X)*(linear k r G H X + slack k r G H X)

def priceLoss (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (1-nested (r-1) H X + rate n r*(1-upperTest k r G H X)) *
    linear k r G H X * slack k r G H X

def distance (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (linear k r G H X - slack k r G H X)^2

theorem on_row {d a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1+d) (l u : ℝ) :
    -(1+d)/4*(l-u)^2 ≤ a*l*u := by
  linarith only [mul_nonneg ha (sq_nonneg (l+u)),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (l-u))]

theorem off_row {d : ℝ} (hd : 0 ≤ d) (q l u : ℝ) :
    -(1+d)*q*(l+u)-(1+d)*q^2-(1+d)/4*(l-u)^2 ≤ (1+d)*l*u := by
  linarith only [mul_nonneg (add_nonneg zero_le_one hd) (sq_nonneg (l+u+2*q))]

theorem missing_point (hk : 2 ≤ k) (hr : 2 ≤ r) (p : Pair (k+1) r G H)
    (q : ℝ) (X : Row n) (hx : X ∈ space r (Fin n)) :
    let d := rate n r
    (-(1+d))*q*lost k r G H X-(1+d)*q^2*(1-ind G X)-(1+d)/4*distance k r G H X ≤
      priceLoss k r G H X := by
  have hd : 0 ≤ rate n r := by unfold rate; positivity
  have h := p.lift (by omega) hx
  dsimp only [priceLoss,lost,distance]
  by_cases inG : X ∈ G
  · have gg : ind G X = 1 := by simp [ind,inG]
    rw [gg,sub_self,zero_mul,mul_zero,mul_zero,sub_zero,zero_sub,← neg_mul,← neg_div]
    have w := h.2.trans gg.le
    have t := p.blend_prob hr k hk X hx
    exact on_row (add_nonneg (sub_nonneg.mpr w) (mul_nonneg hd (sub_nonneg.mpr t.2)))
      (by linarith only [h.1,mul_nonneg hd t.1]) _ _
  have g : ind G X = 0 := by simp [ind,inG]
  have w := le_antisymm (h.2.trans g.le) h.1
  have u : upperTest k r G H X = 0 := by simp [upperTest,blend,g,w]
  rw [g,w,u,sub_zero,one_mul,mul_one,mul_one]
  exact off_row hd _ _ _

theorem missing_avg (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : r ≤ n) (p : Pair (k+1) r G H)
    (q : ℝ) :
    let d := rate n r
    (-(1+d))*q*mean r (lost k r G H) - (1+d)*q^2*(1-mean r (ind G)) -
      (1+d)/4*mean r (distance k r G H) ≤ mean r (priceLoss k r G H) := by
  have ne : (space r (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simpa)
  have s := avg_mono (missing_point hk hr p q)
  simp only [avg_sub,avg_mul_left,avg_const ne] at s
  exact s

#print axioms missing_point
#print axioms missing_avg
end Erdos1020.Slice.Ordered.Sections
