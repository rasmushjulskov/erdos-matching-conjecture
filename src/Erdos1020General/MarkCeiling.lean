import Erdos1020General.MarkCharge

/-! The two uniform ceilings at all exterior labels. The inequality for
the largest exterior coefficient is obtained by taking the first label
in T. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m t r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i j : Fin n}
  {a b d u v z : ℝ}

def eta (n m r : ℕ) := offUnit m r / kap n r

def conversion (m r : ℕ) := upWeight (m+1) r / (1-lowerFail (m+1) (r-1))

def exteriorCap (m r : ℕ) (G : Family n) (H : Row n → ℝ) (cost : ℝ) :=
  pointCap m r G H - eta n m r*(1-lowWeight m r*xParam m*(1/(r:ℝ))) +
    eta n m r * conversion m r * cost

theorem conversion_ineq (hm : 2 ≤ m) (hr : 3 ≤ r) (v0 : 0 ≤ v) (e : v ≤ u) :
    offGain m r u v ≤ conversion m r * ((1-lowerFail (m+1) (r-1))*u+lowerFail (m+1) (r-1)*v) := by
  have t : 2 ≤ r := by omega
  have k : 2 ≤ m+1 := by omega
  have lt := lower_lt k (show 2 ≤ r-1 by omega)
  have f := (weight_lower k t).trans (lower_mono k (by omega : 2 ≤ r-1) (Nat.sub_le r 1))
  have g : upWeight m r ≤ upWeight (m+1) r := by
    have d := Weights.delta hm t
    unfold upWeight
    linarith only [d,show 0 ≤ 1/(6*(m:ℝ)*(m+1)) by positivity]
  have z : 1 ≤ conversion m r := by
    rw [conversion,le_div_iff₀ (sub_pos.mpr lt),one_mul,upWeight]
    exact sub_le_sub_left f _
  have x : 0 ≤ lowWeight m r*(xParam m*(1/(r:ℝ))) := by
    have := low_pos hm t
    have := x_pos hm
    positivity
  have q : conversion m r*(1-lowerFail (m+1) (r-1)) = upWeight (m+1) r :=
    div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
  unfold offGain
  unfold upWeight at g q ⊢
  linarith only [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr e),mul_le_mul_of_nonneg_right z v0,
    mul_nonneg x v0,congrArg (· * (u-v)) q]

theorem off_pos (hm : 2 ≤ m) (hr : 3 ≤ r) :
    0 < offUnit m r ∧ 0 < conversion m r := by
  have k : 2 ≤ m+1 := by omega
  have t : 2 ≤ r := by omega
  exact ⟨div_pos (lower_pos k t) (mul_pos (by positivity) (low_pos k t)),
    div_pos (up_pos k t) (sub_pos.mpr (lower_lt k (by omega)))⟩

theorem eta_eq (hm : 2 ≤ m) (n r : ℕ) :
    eta n m r = lowerFail (m+1) r / (markScale n m r*(1+xParam m)*lowWeight (m+1) r) := by
  have e : (m:ℝ)*(1+xParam m) = m+1 := by rw [xParam]; field_simp
  rw [eta,offUnit,markScale,mul_assoc (kap _ _),e,div_div]
  ring

theorem Frame.site_ceiling (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T) (sharp : Bool) :
    label m (t+1) G H i ≤ exteriorCap m (t+1) G H (bills m t M T j G H 0 0 sharp) := by
  have hr := p.hr
  have h := p.room
  have a := p.off_charge o hi
  have f := single_charge_nn p (hit_nn (ind_range G) (t+1) M T i) (hit_nn o.range (t+1-1) M T i)
  have v0 : 0 ≤ link (t+1-1) H T i := (avg_range fun X _ => o.range _).1
  have e := link_increase o (by omega : 2 ≤ t+1) (by omega) hi
  have z : offGain m (t+1) (link (t+1) (ind G) T i) (link (t+1-1) H T i) ≤
      conversion m (t+1) * siteGain m t G H T i := conversion_ineq p.hm hr v0 e
  have pos := off_pos p.hm hr
  have b := z.trans (mul_le_mul_of_nonneg_left (p.site_uniform o l ls hi sharp) pos.2.le)
  have kn := kap_pos_nat (by omega : 0 < t+1) (off_size p.hm (by omega) p.ground).2.1
  have eq : kap n (t+1:ℕ) * eta n m (t+1) = offUnit m (t+1) := mul_div_cancel₀ _ kn.ne'
  apply le_of_mul_le_mul_left _ kn
  unfold exteriorCap
  rw [mul_add,mul_sub,← mul_assoc (kap _ _) (eta _ _ _),eq,
    ← mul_assoc (kap _ _) (eta _ _ _ * _),← mul_assoc (kap _ _) (eta _ _ _),eq]
  unfold offCost at a
  linarith only [a,f,mul_le_mul_of_nonneg_left b pos.1.le]

#print axioms conversion_ineq
#print axioms eta_eq
#print axioms Frame.site_ceiling
end Erdos1020.Slice.Traces
