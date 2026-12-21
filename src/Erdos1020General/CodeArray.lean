import Erdos1020General.CodeArchive
import Erdos1020General.PencilComplete

/-! Derive the full matching and rigidity statements from signs for one explicit matrix. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

open Certificate Pencil

/-- This matrix is fixed before a certificate or a family is specified. -/
def coefficients (m r : ℕ) (z : Region) : ArrayAt m z :=
  fun i j =>
    Poly.coefficient (order (m+1) z) ((archive m r z)[i.val]?.getD []) j.val

theorem exact_rows (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    Matches m r z (coefficients m r z) := by
  intro f i x hx
  rw [← archive_eval,List.getElem?_map] at hx
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hx
  have t := (List.getElem?_eq_some_iff.mp hp).choose
  rw [archive_length hm hr] at t
  have v := archive_listed m r z p (List.mem_of_getElem? hp)
  rw [zero_add,readAt,dite_eq_left t,scores]
  simp only [coefficients,hp,Option.getD_some]
  exact v.eval (checked (m+1) r z).unpack.1 f

theorem certified (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    ArithmeticAgreement m r z (coefficients m r z) :=
  (exact_rows hm hr z).agreement hm hr

theorem laws (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    RowLaws m r z (coefficients m r z) := (certified hm hr z).formula.laws

/-- Only the arithmetic enclosures, factors and final sign are needed. -/
def Priced (z : Region) (k r : ℕ) :=
  3 ≤ k ∧ 3 ≤ r ∧ Nonempty (SignData (k-1) r z (coefficients (k-1) r z))

theorem Priced.numeric {k : ℕ} (p : Priced z k r) : Numeric z k r :=
  ⟨_,certified (by have := p.1; omega) p.2.1 z,p.2.2⟩

structure Prices : Prop where
  main : ∀ z, z ≠ Region.high → Claims (Priced z) (plan z)
  three : ∀ z, z ≠ Region.high → ThreeClaims (Priced z 3) (Domains.tri z)

theorem Prices.regions (p : Prices) : SixRegions where
  main z h := claims_transfer (fun _ _ t => Priced.numeric t) (p.main z h)
  three z h := ⟨fun r a b => ((p.three z h).grid r a b).numeric,
    fun t ht r hr => ((p.three z h).line t ht r hr).numeric⟩

theorem Prices.sizes (p : Prices) (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  sizes_from_six p.regions n r k hr hk

theorem Prices.equality (p : Prices) {k : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  equality_from_six p.regions hk hr pop

#print axioms exact_rows
#print axioms certified
#print axioms laws
#print axioms Prices.regions
#print axioms Prices.sizes
#print axioms Prices.equality
end Erdos1020.Slice.Traces.Moments.Code
