import Erdos1020General.AnchorLinear

/-! Exact conditional law on a slice with d marked points.
The unnormalized residual after removing d = 0,1 is a positive measure. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s r d : ℕ} {M T : Row n}

theorem block_zero (M T : Row n) (s : ℕ) (f : Row n → ℝ) :
    block s 0 M f T = avg (layer s T) f := by
  simp only [block,layer,powersetCard_zero,tsub_zero,avg,sum_singleton,empty_union,card_singleton,
    Nat.cast_one,div_one]

theorem chance_zero (s m n : ℕ) : chance s m n 0 = avoid s m n := by
  simp [chance,avoid]

theorem mask_split (hd : Disjoint M T) (sz : d ≤ min s M.card) (f : Row n → ℝ) :
    avg (layer s (M ∪ T)) (fun X => mask M d X*f X) =
      chance s M.card T.card d * block s d M f T := by
  have a := split_count hd s (fun j => if j=d then 1 else 0) f
  change _ = _ at a
  refine a.trans ?_
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq']
  by_cases t : d=0
  · subst d
    simp [block_zero,chance_zero]
  have h : d ∈ Icc 1 (min s M.card) := mem_Icc.mpr ⟨by omega,sz⟩
  rw [ite_eq_right (Ne.symm t),ite_eq_left h,zero_add]

theorem mask_mass (hd : Disjoint M T) (sz : d ≤ min s M.card) (ht : s ≤ T.card) :
    avg (layer s (M ∪ T)) (mask M d) = chance s M.card T.card d := by
  have a := mask_split hd sz (fun _ => 1)
  simpa only [block,mul_one,avg_const (powersetCard_nonempty.mpr (show s-d ≤ T.card by omega)),
    avg_const (powersetCard_nonempty.mpr (le_min_iff.mp sz).2)] using a

theorem chance_pos (sz : d ≤ min s M.card) (ht : s ≤ T.card) :
    0 < chance s M.card T.card d :=
  div_pos (mul_pos (by exact_mod_cast Nat.choose_pos (le_min_iff.mp sz).2)
    (by exact_mod_cast Nat.choose_pos (show s-d ≤ T.card by omega)))
    (by exact_mod_cast Nat.choose_pos (show s ≤ M.card+T.card by omega))

theorem Frame.mask_mean (p : Frame m r M T) (hd : d ≤ 1) :
    mean r (mask M d) = chance r M.card T.card d := by
  have h := p.room
  have a := p.hm
  have b := p.hr
  rw [mean,space,← p.all]
  exact mask_mass p.order.disjoint (by rw [p.size]; omega) (by omega)

theorem Frame.mask_ip (p : Frame m r M T) (hd : d ≤ 1) (f : Row n → ℝ) :
    ip r (mask M d) f = mean r (mask M d) * block r d M f T := by
  have a := p.hm
  have b := p.hr
  rw [p.mask_mean hd,ip,dot,space,← p.all]
  exact mask_split p.order.disjoint (by rw [p.size]; omega) f

theorem Frame.mask_cov (p : Frame m r M T) (hd : d ≤ 1) (f : Row n → ℝ) :
    cov r (mask M d) f = mean r (mask M d) * (block r d M f T-mean r f) := by
  rw [cov,p.mask_ip hd,mul_sub]

theorem mask_product (r : ℕ) (M : Row n) (i j : ℕ) :
    cov r (mask M i) (mask M j) =
      mean r (mask M i) * ((if i=j then 1 else 0)-mean r (mask M j)) := by
  rw [cov,mul_sub]
  congr 1
  unfold ip dot mean
  rw [← avg_mul_right]
  refine avg_congr fun X _ => ?_
  unfold mask
  by_cases e : countMark M X=i
  · rw [e]
  simp [e]

theorem Frame.mask_rates (p : Frame m r M T) :
    mean r (mask M 0) = failure (m+1) r ∧ mean r (mask M 1) = lowerFail (m+1) r := by
  rw [p.mask_mean (by decide : 0 ≤ 1),p.mask_mean le_rfl,chance_zero,p.old.1,p.singles.1]
  exact ⟨rfl,rfl⟩

theorem Frame.number_rates (p : Frame m r M T) :
    mean r (number M) = 1/siteScale n r ∧
    cov r (number M) (number M) = markScale n m r*(1-1/(r:ℝ)/siteScale n r) := by
  have hr := p.hr
  have hm := p.hm
  have nz : 0 < n := by have := p.within; omega
  rw [number_mean p.within.le,number_variance (by omega) p.within,p.size,
    siteScale,p.ext_eq,markScale]
  constructor <;> field_simp

#print axioms mask_split
#print axioms chance_pos
#print axioms Frame.mask_cov
#print axioms Frame.number_rates
end Erdos1020.Slice.Traces
