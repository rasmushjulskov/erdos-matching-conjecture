import Erdos1020General.CertConvolution

/-! The certificate test in the finite matching argument. All hypotheses
are pointwise, so a single strictly signed coefficient bound works
simultaneously at every parameter in its certified domain. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Certificate

variable {I J R S T : Type*} [Fintype I] [Fintype J] [Fintype R] [Fintype S] [Fintype T]
  [DecidableEq T] [DecidableEq J]

def accepted (c v : J) (l : ℝ) (B : J → ℝ)
    (w : I → Coeff R) (A : I → J → Coeff S) (eps : I → J → ℝ)
    (add : Option R → Option S → Option T) : Prop :=
  let p := columns add w A
  let chosen := if (p v).top < 0 then shift c v p l else p
  ceiling c chosen B + cost w eps B < 0

def Decomposed (value : ℝ) : Prop :=
  ∃ (m e : ℕ) (b : Fin m → Block) (q w : Fin e → ℝ),
    (∀ i, q i = 0) ∧ value = (∑ j, (b j).value) + ∑ i, w i * q i

theorem Decomposed.nonneg {v : ℝ} (h : Decomposed v) : 0 ≤ v := by
  obtain ⟨_,_,b,q,w,eq,rfl⟩ := h
  exact sos_nonneg b q w eq

theorem sound {c v : J} {l : ℝ} {w : I → Coeff R} {A : I → J → Coeff S}
    {a eps : I → J → ℝ} {z B : J → ℝ} {add : Option R → Option S → Option T}
    {x : R → ℝ} {y : S → ℝ} {t : T → ℝ}
    (ne : v ≠ c) (hc : z c = 1) (hl : l ≤ z v) (hz : ∀ j, |z j| ≤ B j)
    (hx : ∀ i, |x i| ≤ 1) (ht : ∀ i, |t i| ≤ 1) (hm : compatible add x y t)
    (ha : ∀ i j, |a i j - (A i j).val y| ≤ eps i j)
    (test : accepted c v l B w A eps add) :
    ¬ Decomposed (value (fun i => (w i).val x) a z) := by
  intro valid
  have lower := valid.nonneg.trans (residual hx hz ha (collected hm w A))
  unfold accepted at test
  dsimp only at test
  split at test
  · next negative =>
    exact test.not_ge (lower.trans (add_le_add_left (shifted_cap ne ht hc hz hl negative.le) _))
  exact test.not_ge (lower.trans (add_le_add_left (abs_cap ht hc hz _) _))

/-- If every possible realization gives a Gram decomposition of the
linear combination, the strict test excludes any such realization. -/
theorem exclude {Ω : Type*} {c v : J} {l : ℝ} {w : I → Coeff R}
    {A : I → J → Coeff S} {eps : I → J → ℝ} {B : J → ℝ}
    {add : Option R → Option S → Option T} {z : Ω → J → ℝ}
    {x : Ω → R → ℝ} {y : Ω → S → ℝ} {t : Ω → T → ℝ} {a : Ω → I → J → ℝ}
    (ne : v ≠ c) (hc : ∀ o, z o c = 1) (hl : ∀ o, l ≤ z o v)
    (hz : ∀ o j, |z o j| ≤ B j) (hx : ∀ o i, |x o i| ≤ 1)
    (ht : ∀ o i, |t o i| ≤ 1) (hm : ∀ o, compatible add (x o) (y o) (t o))
    (ha : ∀ o i j, |a o i j - (A i j).val (y o)| ≤ eps i j)
    (pos : ∀ o, Decomposed (value (fun i => (w i).val (x o)) (a o) (z o)))
    (test : accepted c v l B w A eps add) : IsEmpty Ω :=
  ⟨fun o => sound ne (hc o) (hl o) (hz o) (hx o) (ht o) (hm o) (ha o) test (pos o)⟩

#print axioms sound
#print axioms exclude
end Erdos1020.Slice.Certificate
