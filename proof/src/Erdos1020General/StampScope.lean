import Erdos1020General.StampBack

/-! A computation can certify multiple areas. It suffices to check their
column words and the real meanings of the program evaluated at the sample. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {m r : ℕ} {a b : Wire.Area} {z : Region}

def Suits (a : Wire.Area) (z : Region) (m r : ℕ) : Prop :=
  products (m+1) z = products ((sample a).1+1) z ∧
  ∀ (w : Frame) (f : Key → ℝ), List.Forall₂ (Means (actual m r) w f)
    (table w (sample a).1 (sample a).2 z) (program m r z f)

def Reuse (a b : Wire.Area) (z : Region) : Prop :=
  ∀ {m r}, 2 ≤ m → 3 ≤ r → Wire.area m r = b → Suits a z m r

theorem reuse_self (a : Wire.Area) (z : Region) : Reuse a a z := by
  intro m r hm hr e
  have t := e.trans (sample_eq a).symm
  refine ⟨same_products t z,?_⟩
  intro w f
  rw [← same_table t]
  exact table_ok hm hr w z f

#print axioms reuse_self
end Erdos1020.Stamp
