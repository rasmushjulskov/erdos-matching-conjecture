import Erdos1020General.ChordCoupling

/-! Conditional exchange. Once the lower row and the disjoint upper
row have been drawn, the inserted point is uniform on the unused points.
All test functions and label weights in this module are arbitrary. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n r : ℕ} {Y : Row n}

def Transport (n r : ℕ) : Prop :=
  ∀ (u : Fin n → ℝ) (Q f : Row n → ℝ),
    ((n-(r-1)-r:ℕ):ℝ) * JointAvg r
      (fun X Y => Q Y * (lin u X - lin u Y) * K r univ f X) =
    ip (r-1) (fun Y => Q Y * (lin u univ - lin u Y)) (K r univ f) -
      ip (r-1) Q (K r univ (fun Z => f Z * lin u Z))

theorem spare (hr : 1 ≤ r) (hn : 2*r ≤ n) (hy : Y ∈ space (r-1) (Fin n)) :
    1+r ≤ Yᶜ.card ∧ Yᶜ.card-r = n-(r-1)-r := by
  rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hy).2]
  omega

theorem conditional_transport (room : 1+r ≤ Yᶜ.card) (u : Fin n → ℝ)
    (a : ℝ) (f : Row n → ℝ) :
    ((Yᶜ.card-r:ℕ):ℝ) * extend Y (fun X => a * (lin u X - lin u Y) * K r univ f X) =
    a * (lin u univ - lin u Y) * K r univ f Y -
      a * K r univ (fun Z => f Z * lin u Z) Y := by
  have pos : (0:ℝ) < (Yᶜ.card-r:ℕ) := by exact_mod_cast (show 0 < Yᶜ.card-r by omega)
  have e : extend Y (fun X => a * (lin u X - lin u Y) * K r univ f X) =
      avg (layer 1 Yᶜ) (fun I => a * (lin u I * K r univ f (Y ∪ I))) := by
    refine avg_congr fun I hI => ?_
    have d := subset_compl_iff_disjoint_left.mp (mem_powersetCard.mp hI).1
    dsimp only
    rw [show lin u (Y ∪ I) = lin u Y + lin u I from sum_union d,add_sub_cancel_left,mul_assoc]
  have sum : lin u Yᶜ = lin u univ - lin u Y := sum_outside u Y
  rw [e,avg_mul_left,weighted_extend room u f,sum]
  change _ = _ * avg (layer r Yᶜ) f -
    a * avg (layer r Yᶜ) (fun Z => f Z * lin u Z)
  rw [← mul_assoc, ← avg_mul_left, ← avg_mul_left, ← avg_mul_left, ← avg_sub]
  refine avg_congr fun Z _ => ?_
  field_simp

theorem transport (hr : 1 ≤ r) (hn : 2*r ≤ n) : Transport n r := by
  intro u Q f
  rw [couples hr (by omega : r ≤ n)]
  unfold ip EMC.Spec.dot
  rw [← avg_mul_left, ← avg_sub]
  refine avg_congr fun Y hy => ?_
  obtain ⟨room,e⟩ := spare hr hn hy
  rw [← e]
  exact conditional_transport room u (Q Y) f

theorem joint_K (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    JointAvg r (fun X Y => Q Y * K r univ f X) =
      ip (r-1) Q (K r univ f) := by
  rw [couples hr (by omega : r ≤ n)]
  refine avg_congr fun Y hy => ?_
  unfold extend
  rw [avg_mul_left]
  exact congrArg (Q Y * ·) (extend_K (spare hr hn hy).1 f)

theorem weighted_nested (hr : 1 ≤ r) (hn : 2*r ≤ n) (Q f : Row n → ℝ) :
    ip r (nested (r-1) Q) (K r univ f) = ip (r-1) Q (K r univ f) := by
  rw [adj_extend hr (by omega : r ≤ n)]
  exact avg_congr fun _ hy => congrArg (_ * ·) (extend_K (spare hr hn hy).1 f)

#print axioms transport
#print axioms weighted_nested
end Erdos1020.Slice
