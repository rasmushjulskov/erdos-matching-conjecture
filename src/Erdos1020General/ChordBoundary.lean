import Erdos1020General.ChordWeights

/-! The boundary matrices. The one-sided measure has a sign after
symmetrizing in the two labels, before performing any average over rows. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {ι : Type*} [Fintype ι] {n k r : ℕ} {G : Family n} {H : Row n → ℝ}
  {c : Fin n → ℝ} {U : Row n → ℝ} {X : Row n} {i j : Fin n}

abbrev Kernel (n : ℕ) := Row n → Fin n → Fin n → ℝ
def Sym (q : Kernel n) : Prop := ∀ X i j, q X i j = q X j i

def flux (H : Row n → ℝ) (c : Fin n → ℝ) (X : Row n) (i j : Fin n) :=
  H (X.erase i) * (c j - c i)

def boundary (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ)
    (q : Kernel n) (F : ι → Kernel n) (a b : ι) :=
  avg (space r (Fin n)) fun X =>
    (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r

def Boundary (r : ℕ) (H : Row n → ℝ) (c : Fin n → ℝ) (U : Row n → ℝ) (F : ι → Kernel n) :=
  ∀ q, Sym q → (∀ X i j, 0 ≤ q X i j) → (∀ a, Sym (F a)) → Positive (boundary r H c U q F)

theorem Decreasing.erase (h : Decreasing H) (hi : i ∈ X) (hj : j ∈ X) (le : i ≤ j) :
    H (X.erase i) ≤ H (X.erase j) := by
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  have x := h (X.erase i) i j lt (mem_erase.mpr ⟨lt.ne.symm,hj⟩) (notMem_erase i X)
  rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨lt.ne,hi⟩)] at x
  exact x

theorem flux_add (h : Decreasing H) (hc : Antitone c) (hi : i ∈ X) (hj : j ∈ X) :
    0 ≤ flux H c X i j + flux H c X j i := by
  unfold flux
  rcases le_total i j with le | le
  · linarith only [mul_nonneg (sub_nonneg.mpr (h.erase hi hj le)) (sub_nonneg.mpr (hc le))]
  linarith only [mul_nonneg (sub_nonneg.mpr (h.erase hj hi le)) (sub_nonneg.mpr (hc le))]

theorem Pair.with_field (h : Pair k r G H) (hc : Antitone c)
    (hu : ∀ X ∈ G, 0 ≤ U X) (hi : i ∈ X) (hj : j ∈ X) :
    0 ≤ U X * ((flux H c X i j + flux H c X j i)/2) := by
  by_cases hx : X ∈ G
  · exact mul_nonneg (hu X hx) (div_nonneg (flux_add h.dec hc hi hj) (by norm_num))
  simp [flux,h.off hx hi,h.off hx hj]

theorem symmetrize (X : Row n) (w : Fin n → Fin n → ℝ) :
    (∑ i ∈ X, ∑ j ∈ X, w i j) = ∑ i ∈ X, ∑ j ∈ X, (w i j + w j i) / 2 := by
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => w j i)]
  ring

theorem Pair.boundary (h : Pair k r G H) (hc : Antitone c)
    (hu : ∀ X ∈ G, 0 ≤ U X) (F : ι → Kernel n) : Boundary r H c U F := by
  intro q hq nz sym
  unfold Slice.boundary
  refine Positive.avg (space r (Fin n)) (fun X a b =>
    (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r) ?_
  intro X _
  let M := fun (i j : Fin n) (a b : ι) =>
    (U X * ((flux H c X i j + flux H c X j i)/2) * q X i j) *
      (F a X i j * F b X i j)
  have he (a b : ι) :
      (∑ i ∈ X, ∑ j ∈ X, U X * flux H c X i j * q X i j * (F a X i j * F b X i j)) / r =
        (r:ℝ)⁻¹ * ∑ i ∈ X, ∑ j ∈ X, M i j a b := by
    rw [div_eq_inv_mul, symmetrize X (fun i j =>
      U X * flux H c X i j * q X i j * (F a X i j * F b X i j))]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold M
    rw [hq X j i, sym a X j i, sym b X j i]
    ring
  simp_rw [he]
  refine Positive.smul (Positive.sum X (fun i a b => ∑ j ∈ X, M i j a b) ?_) (by positivity)
  intro i hi
  refine Positive.sum X (M i) (fun j hj => ?_)
  exact (Positive.outer (fun a => F a X i j)).smul
    (mul_nonneg (h.with_field hc hu hi hj) (nz X i j))

theorem Pair.priced_boundary (h : Pair k r G H) (hr : 2 ≤ r) (hn : r < n)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hu : ∀ X ∈ G, 0 ≤ U X) (F : ι → Kernel n) :
    Boundary r H (price r G H a b t) U F :=
  h.boundary (h.ordered hr hn ha hb ht) hu F

#print axioms Pair.priced_boundary
#print axioms flux_add

end Erdos1020.Slice
