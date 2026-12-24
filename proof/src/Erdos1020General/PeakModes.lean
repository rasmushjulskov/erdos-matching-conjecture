import Erdos1020General.PeakDamping

/-! Quadratic forms of the disjoint residual on a section, including the weighted deletion energy and the remainder after a half step. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ} {u : Row n → ℝ} {x : ℝ}

theorem filtered (h : r+t ≤ S.card) (op : (Row n → ℝ) → Row n → ℝ)
    (w : ℕ → ℝ) (c : ℝ)
    (hs : ∀ g v, dot (layer t S) (op g) v = dot (layer t S) (op v) g)
    (he : ∀ (j : ℕ) (g : Row n → ℝ), Van S t j g → ∀ B ⊆ S, B.card ≤ j →
      dot (layer t S) (op g) (inc B) = w B.card * dot (layer t S) g (inc B))
    (hw : ∀ i, 2 ≤ i → i ≤ r → w i * Slice.factor S.card r t i ≤ c)
    (hu : Van S r 2 u) :
    dot (layer t S) (op (K r S u)) (K r S u) ≤ c * dot (layer r S) u u := by
  let L := fun (g : Row n → ℝ) X => c * g X - K t S (op (K r S g)) X
  have E (g v : Row n → ℝ) : dot (layer r S) (L g) v =
      c * dot (layer r S) g v - dot (layer t S) (op (K r S g)) (K r S v) := by
    unfold L
    rw [sub,scale,dotK,comm (layer t S)]
  rw [← sub_nonneg,← E]
  refine psd L ?_ ?_ u hu
  · intro g v
    rw [E,E,comm _ g v,hs]
  intro j hj jr g hg
  refine ⟨_, sub_nonneg.mpr (hw j hj jr),
    hg.lead (fun i => c-w i * Slice.factor S.card r t i) ?_⟩
  intro B hB hc
  have a := hg.applyK (l := t) (by omega)
  have b : Van S t j (op (K r S g)) := by
    intro I hI hi
    rw [he _ _ a _ hI hi.le, a _ hI hi,mul_zero]
  unfold L
  rw [sub,scale,b.dotK_inc (by omega) hB hc,he _ _ a B hB hc,
    hg.dotK_inc (by omega) hB hc]
  have z : ((-1:ℝ)^B.card)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  unfold signed Slice.factor
  linear_combination - w B.card * EMC.Spec.ratio r (S.card-t) B.card *
    EMC.Spec.ratio t (S.card-r) B.card * dot (layer r S) g (inc B) * z

theorem Steps.forms (s : Steps S.card r t x) (hu : Van S r 2 u) :
    let v := K r S u
    let d := Slice.factor S.card r t 2 * dot (layer r S) u u
    dot (layer t S) (grad t S v) v ≤ 2*d ∧
    dot (layer t S) (damp t S v) (damp t S v) ≤ x^2*d := by
  have p := s.room
  obtain ⟨ht,tr⟩ := s.ranks
  have j : 2*t ≤ S.card := by omega
  have i : r+t ≤ S.card := by omega
  dsimp only
  constructor
  · rw [← mul_assoc]
    exact filtered i (grad t S) (level S.card) _ (grad_symm t S)
      (fun _ _ hg _ hB hc => grad_inc ht j hg hB hc) (fun _ h _ => s.energy h) hu
  · rw [damp_symm,← mul_assoc]
    refine filtered i (fun g => damp t S (damp t S g)) (fun k => (1-level S.card k/2)^2)
      _ ?_ ?_ (fun _ h e => s.error h e) hu
    · intro g v
      rw [damp_symm,damp_symm _ _ (damp _ _ v),comm]
    intro k g hg B hB hc
    rw [damp_inc ht j (damp_van ht j hg) hB hc,damp_inc ht j hg hB hc,← mul_assoc,sq]

#print axioms filtered
#print axioms Steps.forms
end Erdos1020.Slice.Traces.Peak
