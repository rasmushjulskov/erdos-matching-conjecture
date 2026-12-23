import Erdos1020General.OuterBoost

/-! Conditional first moments of a centred label sum. The derivative cost and the positive-cubic bound use the same return identity. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {a : Fin n → ℝ} {Y : Row n}

theorem scale_eq (hr : 2 ≤ r) (hn : r < n) :
    cutScale n r = (r:ℝ)/Clip.ell n r := by
  have x := Clip.bpos hn
  have y : 0 < n := by omega
  rw [cutScale,Clip.ell,show n-r+1=n-(r-1) by omega,← Clip.B]
  field_simp

theorem jump_eq (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hy : Y ∈ space (r-1) (Fin n)) (X : Row n) :
    increment (lin a) X Y = Clip.jump r a X Y := by
  have u := card_pos.mpr (Clip.space_free hn hy)
  have e : lin a Yᶜ = -lin a Y := by
    change lin a (univ \ Y) = _
    rw [lin,sum_outside,ha,zero_sub,lin]
  rw [increment,extend_lin u,e,Clip.jump,Clip.size hy]
  ring

theorem jump_shift (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hy : Y ∈ space (r-1) (Fin n)) {i : Fin n} (hi : i ∈ Yᶜ) :
    increment (lin a) (insert i Y) Y = Clip.shift r a Y i := by
  rw [jump_eq hr hn ha hy,Clip.jump,Clip.shift,lin,lin,sum_insert (mem_compl.mp hi)]
  ring

theorem jump_zero (hn : r < n) (hy : Y ∈ space (r-1) (Fin n)) (f : Row n → ℝ) :
    extend Y (fun X => increment f X Y) = 0 := by
  have u := card_pos.mpr (Clip.space_free hn hy)
  unfold increment extend
  rw [avg_sub,avg_const (powersetCard_nonempty.mpr u),sub_self]

theorem jump_sq (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hy : Y ∈ space (r-1) (Fin n)) :
    cutScale n r*extend Y (fun X => increment (lin a) X Y ^ 2) ≤ inflation n r*variance r a := by
  have b := Clip.bpos hn
  have t := Clip.tpos hr
  have u : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have p : 0 < (n:ℝ)-r := sub_pos.mpr (by exact_mod_cast hn)
  have e : Clip.mass r a = inflation n r*variance r a := by
    rw [Clip.mass,inflation,variance,kap]
    field_simp
  have v := Clip.shift_var hr hn ha hy
  rw [scale_eq hr hn,Clip.singleton_mean,← e]
  have z : (avg Yᶜ fun i => increment (lin a) (insert i Y) Y^2) =
      avg Yᶜ (fun i => Clip.shift r a Y i^2) :=
    avg_congr fun _ hi => congrArg (· ^ 2) (jump_shift hr hn ha hy hi)
  rw [z]
  exact v.trans (sub_le_self _ (by positivity))

theorem return_label (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0) (f : Row n → ℝ) :
    cutScale n r*JointAvg r (fun X Y => increment (lin a) X Y*f X) = ip r (lin a) f := by
  have u := Clip.ell_pos hr hn
  rw [scale_eq hr hn,JointAvg,← avg_mul_left]
  refine avg_congr fun X hx => ?_
  have h : (avg (layer (r-1) X) fun Y => increment (lin a) X Y) =
      avg (layer (r-1) X) (Clip.jump r a X) := by
    refine avg_congr fun Y hy => jump_eq hr hn ha ?_ _
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩
  rw [avg_mul_right,h,Clip.jump_mean hr hn hx]
  field_simp

theorem return_increment (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0) (f : Row n → ℝ) :
    cutScale n r*JointAvg r (fun X Y => increment (lin a) X Y*increment f X Y) = ip r (lin a) f := by
  rw [← return_label hr hn ha f,couples (by omega) hn.le,couples (by omega) hn.le]
  congr 1
  refine avg_congr fun Y hy => ?_
  have u := jump_zero hn hy (lin a)
  unfold extend at u ⊢
  simp only [show ∀ X, increment f X Y = f X-extend Y f from fun X => rfl,mul_sub,avg_sub,avg_mul_right,u,
    zero_mul,sub_zero]

theorem cut_lin (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0) :
    cut r (lin a) = variance r a := by
  simp only [cut,sq,return_increment hr hn ha,variance_eq (by omega) hn ha,ip,dot,mean]

#print axioms scale_eq
#print axioms jump_eq
#print axioms jump_shift
#print axioms jump_zero
#print axioms jump_sq
#print axioms return_label
#print axioms return_increment
#print axioms cut_lin
end Erdos1020.Slice.Traces.Outer
