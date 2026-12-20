import Erdos1020General.ChordDensity
import Erdos1020General.ChordBoundary

/-! The two nonnegative localizing factors on a selected upper row.
The hypotheses use k+1 rows, the invocation of LS uses k. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ} {X : Row n}

def rate (n r : ℕ) := (r:ℝ) / (n-r:ℕ)
def slack (k r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  (upWeight k r - K r univ (upperTest k r G H) X) / (rate n r * lowWeight (k+1) r)

def label (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  price r G H (upWeight k r) (lowWeight k r) (lowWeight (k+1) r)

def Localizes (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  ∀ X ∈ G, 0 ≤ slack k r G H X ∧
    K r univ (nested (r-1) H) X ≤ target k r ∧
    rate n r * lowWeight (k+1) r * slack k r G H X ≤ upWeight k r

theorem off_size (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    n-r = k*r-1 ∧ r < n ∧ 2*r ≤ n := by
  have cap := (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  rw [Nat.succ_mul] at pop
  omega

theorem rate_pos (hr : 2 ≤ r) (hn : r < n) : 0 < rate n r :=
  div_pos (by exact_mod_cast (show 0 < r by omega)) (by exact_mod_cast Nat.sub_pos_of_lt hn)

theorem Pair.off_upper (h : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) (hx : X ∈ G) :
    K r univ (upperTest k r G H) X ≤ upWeight k r ∧
    K r univ (nested (r-1) H) X ≤ target k r := by
  have eq : Xᶜ.card = k*r-1 := by
    rw [card_compl,Fintype.card_fin,h.uniform _ hx,(off_size hk hr pop).1]
  have size : r ≤ Xᶜ.card := by rw [eq]; exact (ChordCut.room hk hr rfl).trans (Nat.sub_le _ _)
  have sup : K (r-1) univ H X ≤ K (r-1) univ (ind (Positives H)) X :=
    avg_mono fun Y _ => h.dom Y
  rw [K_count h.pos_uniform,eq] at sup
  rw [K_test size, K_count h.uniform, eq, K_nested (S := univ) (X := X) size]
  constructor
  · have u := comparison hk hr _ _
      (row_bound hk (by omega) pop ls h.shifted h.uniform h.pos_sub hx)
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left sup (low_pos hk hr).le) _) u
  exact sup.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast row_lower hk hr pop ls h.shifted h.uniform h.pos_sub hx)
    (Nat.cast_nonneg _))

theorem Pair.localizes (h : Pair (k+1) r G H) (hk : 2 ≤ k) (hr : 2 ≤ r)
    (pop : n = (k+1)*r-1) (ls : LSStatement k r) : Localizes k r G H := by
  intro X hx
  obtain ⟨le,t⟩ := h.off_upper hk hr pop ls hx
  have pos := mul_pos (rate_pos hr (off_size hk hr pop).2.1) (low_pos (by omega : 2 ≤ k+1) hr)
  refine ⟨div_nonneg (sub_nonneg.mpr le) pos.le,t,?_⟩
  rw [slack, mul_div_cancel₀ _ pos.ne']
  refine sub_le_self _ (div_nonneg (sum_nonneg fun Z _ => ?_) (Nat.cast_nonneg _))
  apply add_nonneg
  · apply mul_nonneg (up_nonneg hk hr)
    unfold ind
    split <;> norm_num
  apply mul_nonneg (low_pos hk hr).le
  exact div_nonneg (sum_nonneg fun Y _ => (h.range Y).1) (Nat.cast_nonneg _)

theorem Pair.boundary_test {ι : Type*} [Fintype ι] (h : Pair (k+1) r G H)
    (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ls : LSStatement k r)
    (F : ι → Kernel n) :
    Boundary r H (label k r G H) (slack k r G H) F ∧
    Boundary r H (label k r G H) (fun _ => 1) F := by
  have e {U : Row n → ℝ} := h.priced_boundary (ι := ι) (U := U) hr (off_size hk hr pop).2.1 (up_nonneg hk hr)
    (low_pos hk hr).le (low_pos (by omega : 2 ≤ k+1) hr).le
  exact ⟨e (U := slack k r G H) (fun X hx => (h.localizes hk hr pop ls X hx).1) F,
    e (U := fun _ => 1) (fun _ _ => zero_le_one) F⟩

#print axioms Pair.off_upper
#print axioms Pair.localizes
#print axioms Pair.boundary_test
end Erdos1020.Slice
