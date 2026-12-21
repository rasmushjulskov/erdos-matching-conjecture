import Erdos1020General.SectionField
import Erdos1020General.ChordRange

/-! The four successive thresholds are ordered. Taking their conditional
means before applying a square avoids introducing an extra probability space. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def Nested4 (g m h j : ℝ) : Prop := 0 ≤ j ∧ j ≤ h ∧ h ≤ m ∧ m ≤ g ∧ g ≤ 1

def mix4 (A B C D g m h j : ℝ) := A*(g-m)+B*(m-h)+C*(h-j)+D*j

theorem jensen {g m h j : ℝ} (ord : Nested4 g m h j) (A B C D : ℝ) :
    (mix4 A B C D g m h j)^2 ≤ mix4 (A^2) (B^2) (C^2) (D^2) g m h j := by
  obtain ⟨j0,jh,hm,mg,g1⟩ := ord
  let z := mix4 A B C D g m h j
  have t := mul_nonneg (sub_nonneg.mpr g1) (sq_nonneg z)
  have a := mul_nonneg (sub_nonneg.mpr mg) (sq_nonneg (z-A))
  have b := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (z-B))
  have c := mul_nonneg (sub_nonneg.mpr jh) (sq_nonneg (z-C))
  have d := mul_nonneg j0 (sq_nonneg (z-D))
  change z^2 ≤ _
  have e : z*z = z*(A*(g-m)+B*(m-h)+C*(h-j)+D*j) := rfl
  unfold mix4
  linarith only [t,a,b,c,d,e]

theorem chain (p : Pair k r G H)
    (hy : Y ∈ layer (r-1) (ground a)) :
    H Y ≤ part a (ind G) Y := by
  have out : a ∉ Y := fun h => notMem_erase _ _ ((mem_powersetCard.mp hy).1 h)
  by_cases pos : 0 < H Y
  · have e := p.insert pos out
    simpa [part,ind,e] using (p.range Y).2
  exact (le_of_not_gt pos).trans (ind_range _ _).1

theorem moved (ha : Final a) (r : ℕ) {G : Family n} (sh : IsLeftShifted G)
    {X : Row n} (hx : X ∈ layer r (ground a)) (hr : 1 ≤ r)
    (hy : Y ∈ layer (r-1) X) : part a (ind G) Y ≤ ind G X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  obtain ⟨yx,ys⟩ := mem_powersetCard.mp hy
  obtain ⟨i,hi,off,e⟩ := Traces.one_more yx (by omega)
  have no : a ∉ X := fun h => notMem_erase _ _ (sub h)
  have ia : i ≠ a := by rintro rfl; exact no hi
  rw [← e]
  exact (decreasing_ind sh).compare (ha _ ia) off (fun h => no (yx h))

theorem conditional_chain (ha : Final a) (hr : 2 ≤ r) (p : Pair k r G H)
    {X : Row n} (hx : X ∈ layer r (ground a)) :
    Nested4 (ind G X) (nested (r-1) (part a (ind G)) X)
      (nested (r-1) H X) (nested (r-1) (liftPart r a H) X) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have ne : (layer (r-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  have off (Y : Row n) (hy : Y ∈ layer (r-1) X) : Y ∈ layer (r-1) (ground a) :=
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp hy).1.trans sub,(mem_powersetCard.mp hy).2⟩
  refine ⟨(avg_range fun Y hy => ?_).1, avg_mono (fun Y hy => (lifted ha hr p (off Y hy)).2),
    avg_mono (fun Y hy => chain p (off Y hy)),?_,(ind_range _ _).2⟩
  · have h := lifted ha hr p (off Y hy)
    exact ⟨h.1,h.2.trans (p.range _).2⟩
  rw [← avg_const ne (ind G X)]
  exact avg_mono fun Y hy => moved ha r p.shifted hx (by omega) hy

#print axioms jensen
#print axioms moved
#print axioms conditional_chain
end Erdos1020.Slice.Ordered.Sections
