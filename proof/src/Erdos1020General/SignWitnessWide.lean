import Erdos1020General.SignWitnessRectTable

/-! Final coefficients with the full error field of 200 bits.

The packed check also tests the shape of each final coefficient, which bounds
its error by `2^160`. That bound protects later sums of shared powers. The
final coefficients enter no such sum. The product check below recovers the
exact value, norm and error of the frozen product from the word itself, so it
needs no test of the shape. All inputs of the linear forms still satisfy the
packed bounds. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Wide
open Erdos1020.Dyad Finset Replay Rect
open Erdos1020.Symbolic (Power Linear)

variable {word row h c : ℕ → ℕ} {i n m : ℕ}

def coeffOK (word row h c : ℕ → ℕ) (i : ℕ) : Bool :=
  force (fun t => force (fun p =>
    and (rowCheck t) <|
    productOK (moves valueSteps (combine t p)) (normOf t) (errOf t)
      (slots (force h i)) (normOf (force h i)) (errOf (force h i))
      (slots (c i)) (normOf (c i)) (errOf (c i))) (posSum word (row i))) (absSum word (row i))

theorem coeff_eq (hf : ∀ i, Fits (word i)) (ok : coeffOK word row h c i = true) :
    Ball.product ⟨15,6⟩ (Replay.form (Rect.balls word) (terms (row i))) (ballAt (h i)) =
      ballAt (c i) := by
  simp only [coeffOK,force_eq,Bool.and_eq_true] at ok
  obtain ⟨a,p⟩ := ok
  rw [show Rect.balls word = fun i => ballAt (word i) from rfl,row_form hf a]
  exact product_eq p

theorem coeffs_every (hf : ∀ i, Fits (word i)) (ok : Holds (coeffOK word row h c) 0 n) :
    every (checkBall (fun i => Ball.product ⟨15,6⟩ (Replay.form (Rect.balls word) (terms (row i)))
      (Rect.balls h i)) (Rect.balls c)) 0 n = true := by
  apply Holds.every
  intro i a b
  change sameBall (Ball.product _ _ (ballAt (h i))) _ = true
  rw [coeff_eq hf (ok i a b)]
  simp [sameBall,Rect.balls]

/-- The packed check implies the wide one, with the same words. -/
theorem of_packed (ok : Rect.coeffOK word row h c i = true) : coeffOK word row h c i = true := by
  simp only [Rect.coeffOK,coeffOK,force_eq,Bool.and_eq_true] at ok ⊢
  exact ⟨ok.1,ok.2.2⟩

theorem coefficients_ok {inputs : Inputs} {c : Compiled} {ps : Array Power}
    {row out inv cEdge cOut cWord coeff : ℕ → ℕ} {k d q : ℕ}
    (shape : c.numerators = ⟨ps,vec n (fun i => terms (row i))⟩)
    (chain : c.powers.evaluate ⟨15,6⟩ inputs.read = vec m (pick k (Rect.balls word) out))
    (hf : ∀ i, Fits (named m k out word i))
    (den : (values ⟨15,6⟩ inputs c.denom c.denomPowers).map (Ball.inverse ⟨15,6⟩) = vec d (Rect.balls inv))
    (divs : c.divisors = stage q (fun i => pair (cEdge i)) n cOut)
    (head : Nat.beq (cWord 0) oneWord = true)
    (nodes : Holds (nodeOK (clip d inv) cEdge cWord) 0 q)
    (h : Holds (coeffOK (named m k out word) row (picked q cWord cOut) coeff) 0 n) :
    coefficients ⟨15,6⟩ inputs c = vec n (Rect.balls coeff) := by
  refine via_coefficients (by rw [shape]; exact forms_eq (l := fun i => terms (row i)) chain) den
    (by rw [divs,clip_get]; exact stage_ok head nodes n cOut) ?_
  rw [picked_eq]
  exact coeffs_every hf h

#print axioms coeff_eq
#print axioms of_packed
#print axioms coefficients_ok
end Erdos1020.Slice.SignWitness.Wide
end
