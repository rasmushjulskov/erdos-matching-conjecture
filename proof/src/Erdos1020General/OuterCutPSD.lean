import Erdos1020General.OuterDecay

/-! The difference of the two squared disjoint averages controls the cost of deleting one point. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {d j t : ℕ} {S B : Row n} {f : Row n → ℝ}

theorem lead_back (room : r+t ≤ S.card) (h : Van S r j f) (sub : B ⊆ S) (len : B.card ≤ j) :
    dot (layer r S) (K t S (K r S f)) (inc B) =
      Slice.factor S.card r t B.card * dot (layer r S) f (inc B) := by
  rw [(h.applyK (l := t) (by omega)).dotK_inc (by omega) sub len,
    h.dotK_inc (by omega) sub len,← mul_assoc,signed,signed,
    mul_mul_mul_comm ((-1:ℝ)^B.card) (Spec.ratio _ _ _),← mul_pow,neg_one_mul,
    neg_neg,one_pow,one_mul]
  rfl

theorem cut_spectral (ht : 1 ≤ t) (h2 : 2*t ≤ S.card) (room : r+t ≤ S.card)
    (z : Slice.factor S.card r t 1 ≤ 1/2) (hd : 1 ≤ d) (hf : Van S r d f) :
    cutScale S.card t * (dot (layer t S) (K r S f) (K r S f) -
      dot (layer (t-1) S) (K r S f) (K r S f)) ≤
    (d:ℝ)*Slice.factor S.card r t d * dot (layer r S) f f := by
  let c := (d:ℝ)*Slice.factor S.card r t d
  let U := fun (g : Row n → ℝ) X =>
    c*g X-cutScale S.card t*(K t S (K r S g) X-K (t-1) S (K r S g) X)
  have E (g v : Row n → ℝ) : dot (layer r S) (U g) v =
      c*dot (layer r S) g v-cutScale S.card t*
      (dot (layer t S) (K r S v) (K r S g)-dot (layer (t-1) S) (K r S v) (K r S g)) := by
    unfold U
    rw [Spec.sub,scale,scale,Spec.sub,dotK S t r,dotK S (t-1) r]
  rw [← sub_nonneg]
  change 0 ≤ c * _ - _
  rw [← E]
  refine psd U ?_ ?_ f hf
  · intro g v
    rw [E,E,comm _ g v,comm (layer t S),comm (layer (t-1) S)]
  intro j hj _ g hg
  have p := le_trans (cut_factor ht h2 (hd.trans hj) r) (degree_drop room hd hj z)
  refine ⟨_,sub_nonneg.mpr p,hg.lead (fun i => c-cutScale S.card t*
    (Slice.factor S.card r t i-Slice.factor S.card r (t-1) i)) ?_⟩
  intro B hB len
  unfold U
  rw [Spec.sub,scale,scale,Spec.sub,lead_back room hg hB len,
    lead_back (by omega : r+(t-1) ≤ S.card) hg hB len]
  ring

theorem cut_pair (ht : 1 ≤ t) (room : 2*r ≤ n) (le : t ≤ r)
    (z : Slice.factor n r t 1 ≤ 1/2) (hd : 1 ≤ d) (u : d ≤ 2)
    (hf : Van univ r d f) :
    ip t (K r univ f) (K r univ f) ≤ Slice.factor n r t d * ip r f f ∧
    cutScale n t * (ip t (K r univ f) (K r univ f) -
      ip (t-1) (K r univ f) (K r univ f)) ≤ 2*(Slice.factor n r t d * ip r f f) := by
  have h : (univ : Row n).card = n := by simp
  have a : r+t ≤ (univ : Row n).card := by omega
  have h1 := cross_bound a d f hf
  have h2 := cut_spectral ht (by omega) a (by rwa [h]) hd hf
  rw [h] at h1 h2
  rw [mul_assoc] at h2
  exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast u)
    (mul_nonneg (factor_nn _ _ _ _) (nonneg _ _)))⟩

#print axioms lead_back
#print axioms cut_spectral
#print axioms cut_pair
end Erdos1020.Slice.Traces.Outer
