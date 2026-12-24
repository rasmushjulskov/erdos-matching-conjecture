import Erdos1020General.NodeLower

/-! The necessary inequality between the two estimates of the income. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {p : Data} {c s t a b : ℝ}

theorem Data.K_pos (p : Data) (k : ℕ) {b c γ : ℝ} (h : 0 ≤ b) : 0 ≤ p.K k b c γ := by
  have t := (p.Tpos k (le_refl (0:ℝ))).le
  have e : 0 ≤ p.kl k 0 := (p.dd_pos k (by
    have := p.left (le_refl (0:ℝ))
    simp only [Data.Good,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl) <;> exact this)).le
  have w := add_pos p.ap p.cp
  unfold Data.K
  exact add_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) h) t)
    (le_max_of_le_right (by positivity))

def squareCharge (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) (c : ℝ) :=
  2*inclusion m r*xParam m^2*higherLoss m r G H*expense p k m r (c+drift m r c)

def lower (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) (c s t a b : ℝ) :=
  mean (r-1) H*(1-p.eta k)-odds m r*momentCharge p k m r G H c s t-
    linearCharge p k m r n a b-squareCharge p k m r G H c

variable (q : Scene m r M T G H)
include q

theorem floor_bound (z : Match p m r G H) (k : ℕ) (d : Sampling p m r G H c s t)
    (e : Costs m r G H a b) :
    lower p k m r G H c s t a b ≤ JointAvg r (earning p k m r G H) := by
  have hr := q.f.hr
  have hn := q.f.within
  let K := expense p k m r (c+drift m r c)
  have y0 : ∃ Y, Y ∈ space (r-1) (Fin n) := powersetCard_nonempty.mpr (by simp; omega)
  obtain ⟨Y0,hy0⟩ := y0
  have c0 : 0 ≤ c := (abs_nonneg _).trans (d.label ⟨0,by omega⟩)
  have d0 : 0 ≤ drift m r c := (abs_nonneg _).trans (lift_cap q.f d.label hy0)
  have k0 : 0 ≤ K := p.K_pos k (add_nonneg c0 d0)
  have o := (odds_pos q.f.hm hr).le
  rw [couples (by omega : 1 ≤ r) hn.le]
  have low : avg (space (r-1) (Fin n)) (fun Y => H Y*(1-p.eta k)+
      odds m r*(H Y*moments p k m r G H Y)+
      H Y*(inclusion m r*p.beta k (Low.Z m r G H Y)*
        (diffScale m r*corr m r G H Y-energy m r G H))-odds m r*K*blur m r G H Y) ≤
      avg (space (r-1) (Fin n)) (fun Y => extend Y fun X => earning p k m r G H X Y) := by
    apply avg_mono
    intro Y hy
    have i := income_mean (b₀ := c+drift m r c) q z k hy
      (fun X hx sub => jump_cap q d.label hy hx sub)
    have b0 : 0 ≤ blur m r G H Y :=
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have j := mul_nonneg (sub_nonneg.mpr (q.o.range Y).2) (mul_nonneg (mul_nonneg o k0) b0)
    apply le_trans _ i
    unfold K at j ⊢
    linarith only [j]
  apply le_trans _ low
  rw [avg_sub,avg_add,avg_add,avg_mul_right,avg_mul_left,avg_mul_left]
  have i := mul_le_mul_of_nonneg_left (moment_total q z k d) o
  have j := linear_total (p := p) q k e
  have u : avg (space (r-1) (Fin n)) (blur m r G H) ≤
      2*(1-inclusion m r)*xParam m^2*higherLoss m r G H := by
    have h := square_increment q.f (by have := q.hm; omega) G H
    rw [couples (by omega : 1 ≤ r) hn.le] at h
    exact h
  have v := mul_le_mul_of_nonneg_left u (mul_nonneg o k0)
  have w := odds_id hr m
  unfold lower squareCharge
  change _ ≤ mean (r-1) H*_+odds m r*ip (r-1) H (moments p k m r G H)+mean (r-1) _-_
  linear_combination i+j+v+(2*K*xParam m^2*higherLoss m r G H)*w

theorem necessary (z : Match p m r G H) (k : ℕ) (d : Sampling p m r G H c s t)
    (e : Costs m r G H a b) (h : 0 < mean (r-1) H) :
    lower p k m r G H c s t a b ≤ ceiling p k m r G H :=
  (floor_bound q z k d e).trans (ceiling_bound q p k h)

#print axioms Data.K_pos
#print axioms floor_bound
#print axioms necessary
end Erdos1020.Slice.Traces.Peak.Nodes
