import Erdos1020General.OppositePair

/-! The three-row product inequality in terms of the blend T, its
disjoint average and the discrepancy V. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered
variable {n r : ℕ} {G : Family n} {H f : Row n → ℝ}

theorem polar (r : ℕ) (u w : Row n → ℝ) :
    let T := fun X => (1/2:ℝ)*u X + (1/2:ℝ)*w X
    let V := fun X => u X - w X
    ip r (K r univ T) T - ip r (K r univ V) V / 4 = ip r u (K r univ w) := by
  let e := dotK (univ : Row n) r r u w
  dsimp only [ip,space]
  rw [comm _ u (K r univ w)]
  have t : K r univ (fun X => (1/2:ℝ)*u X + (1/2:ℝ)*w X) =
      fun X => (1/2:ℝ)*K r univ u X + (1/2:ℝ)*K r univ w X := by
    ext X
    simp only [K,avg_add,avg_mul_left]
  have v : K r univ (fun X => u X-w X) =
      fun X => K r univ u X - K r univ w X := by
    ext X
    exact avg_sub _ _ _
  rw [t,v,EMC.Spec.add,EMC.Spec.sub,EMC.Spec.scale,EMC.Spec.scale]
  simp only [comm _ (K r univ u) (fun X => (1/2:ℝ)*u X + (1/2:ℝ)*w X),
    comm _ (K r univ w) (fun X => (1/2:ℝ)*u X + (1/2:ℝ)*w X),
    comm _ (K r univ u) (fun X => u X-w X),comm _ (K r univ w) (fun X => u X-w X),
    EMC.Spec.add,EMC.Spec.sub,EMC.Spec.scale]
  linarith only [e,comm (layer r univ) (K r univ u) w,comm (layer r univ) (K r univ w) u]

theorem budget (p : Probability r f) : ip r (K r univ f) f ≤ mean r f := by
  refine avg_mono fun X hx => ?_
  have h : K r univ f X ≤ 1 :=
    (avg_range fun Y hy => p Y (mem_powersetCard.mpr
      ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩)).2
  exact mul_le_of_le_one_left (p _ hx).1 h

theorem product_min (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1) :
    let T := upperTest 2 r G H
    ip r (K r univ T) T - excess r G H / 4 ≤ mean r (offProduct r G H) := by
  have t := budget (p.gap_prob (by omega))
  rw [gap_mean (by omega : r ≤ n)] at t
  have e := polar r (ind G) (nested (r-1) H)
  dsimp only at e
  dsimp only [upperTest,blend,upWeight]
  rw [Weights.two_eq hr,show (1:ℝ)-1/2=1/2 by norm_num,mean_product hr pop]
  unfold blend
  unfold gapField at t
  linarith only [e,t]

theorem tangent (p : Probability r f) (g h : Row n → ℝ)
    (bound : ∀ X ∈ space r (Fin n), g X ≤ (1-f X)*(h X)^2) :
    mean r g ≤ ip r h h - 2*mean r f*ip r h f + mean r f^3 := by
  have e : mean r f^3 = mean r f^2 * mean r f := by ring
  rw [e]
  unfold ip dot mean
  rw [← avg_mul_left _ (2*_),← avg_mul_left _ (_^2),← avg_sub,← avg_add]
  refine avg_mono fun X hx => ?_
  linarith only [bound X hx,mul_nonneg (p _ hx).1 (sq_nonneg (h X-avg (space r (Fin n)) f))]

theorem observation (p : Pair 3 r G H) (hr : 2 ≤ r) (pop : n = 3*r-1) :
    let T := upperTest 2 r G H
    let W := K r univ T
    let m := mean r T
    (1+2*m)*ip r W T ≤ m^3 + ip r W W + excess r G H/4 := by
  have a := product_min p hr pop
  have b := tangent (p.blend_prob hr 2 le_rfl) _ _ (fun _ hx => off_bound p hr pop hx)
  dsimp only at a ⊢
  linarith only [a,b]

#print axioms polar
#print axioms observation
end Erdos1020.Slice.Ordered
