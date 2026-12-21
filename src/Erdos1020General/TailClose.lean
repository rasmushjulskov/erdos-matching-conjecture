import Erdos1020General.TailFourth

/-! The projected boundary has too much mass to have energy at most 1/16.
Together with the strip bounds this removes the energy hypothesis. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

theorem Pair.active (p : Pair k r G H) (hr : 1 ≤ r)
    {X Y : Row n} (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X)
    (pos : 0 < H Y) : X ∈ G := by
  obtain ⟨sub,sy⟩ := mem_powersetCard.mp hy
  exact completes_superset (G := G) (H := Positives H)
    (fun _ e _ v => p.insert (mem_filter.mp e).2 v) (mem_filter.mpr ⟨mem_univ _,pos⟩) sub
    (by rw [sy,(mem_powersetCard.mp hx).2]; omega)

theorem Obstruction.tail_integral (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (small : energy k r G H ≤ 1/16) :
    moment r H (label k r G H) (slack k r G H) (xParam k) ≤
      supportMass k r G H + 4/27*(1343/1000)*energy k r G H + 108/1000*xParam k := by
  let c := label k r G H
  let x := xParam k
  let U := slack k r G H
  let u := avgSlack k r G H
  let W := higherSlack k r G H
  have xp : 0 < x := x_pos (by omega)
  have eq : JointAvg r (fun X Y => H Y * U X) = supportMass k r G H := by
    simp only [JointAvg,supportMass,ip,dot,nested,avg_mul_right,U]
  have z : JointAvg r (fun X Y => x * (H Y*reduced c x X Y*U X - H Y*U X)) ≤
      JointAvg r (fun X Y => (4/27*x+83/128*x^2)*reduced c x X Y^4 +
        1/40*W X^2+(2/3*x^2)*diff c X Y^2) := by
    refine JointAvg.mono fun X hx Y hy => tail_pay xp.le (p.range Y).1 (p.range Y).2 ?_
      (p.mean_sign (by omega) (by omega) pop) ?_
    · rcases (p.range Y).1.eq_or_lt with a | b
      · simp [← a]
      exact mul_nonneg b.le (p.localizes (by omega) (by omega) pop ls X
        (p.active (by omega) hx hy b)).1
    unfold reduced W higherSlack U c
    ring
  rw [JointAvg.scale,JointAvg.sub,eq,JointAvg.add,JointAvg.add,JointAvg.scale,
    JointAvg.scale,JointAvg.scale,JointAvg.upper] at z
  rw [show mean r (fun X => W X^2) = ip r W W by simp only [mean,sq,ip,dot]] at z
  change x * (moment r H c U x - supportMass k r G H) ≤ _ at z
  have a := mul_le_mul_of_nonneg_left (p.reduced_bound hk hr pop ls small)
    (show 0 ≤ 4/27*x+83/128*x^2 by positivity)
  have b := p.small_higher hk hr pop
  have d := mul_le_mul_of_nonneg_left (p.deleted_bound hk hr pop ls small) (sq_nonneg x)
  apply le_of_mul_le_mul_left _ xp
  unfold c U W x at *
  linarith only [z,a,b,d,mul_le_mul_of_nonneg_left small (sq_nonneg (xParam k)),
    sq_nonneg (xParam k)]

theorem Obstruction.corner (p : Obstruction (k+1) r G H) (hk : 24 ≤ k)
    (hr : 24 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r) :
    1/16 < energy k r G H := by
  by_contra! h
  linarith only [p.boundary_min hk hr pop ls h,p.mass_bound hk hr pop ls h,
    p.tail_integral hk hr pop ls h,p.energy_pos (by omega) (by omega) pop ls,
    x_pos (by omega : 2 ≤ k)]

theorem corner_certified : CornerInput := fun _ _ hk hr ls _ _ p => p.corner hk hr rfl ls
theorem energy_certified : EnergyInput := by_corner corner_certified
theorem window_of_exterior : ExteriorInput → BoundsInput := gap_windows energy_certified

#print axioms Obstruction.tail_integral
#print axioms Obstruction.corner
#print axioms energy_certified
#print axioms window_of_exterior
end Erdos1020.Slice
