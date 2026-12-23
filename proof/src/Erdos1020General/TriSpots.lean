import Erdos1020General.TriJoin
import Erdos1020General.PocketTarget

/-! Every piece whose matching number is fixed at two is excluded, in
every region and at every rank it covers. -/

namespace Erdos1020.Pocket
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad
variable {z : Region} {p : Spot}

/-- The piece only covers matching number two. -/
def atTwo : Spot → Bool
  | .fixed m _ => m == 2
  | .vertical m _ => m == 2
  | _ => false

theorem atTwo_applies {m r : ℕ} (h : atTwo p = true) (a : Applies p m r) : m = 2 := by
  cases p with
  | fixed i j => exact a.1.trans (eq_of_beq h)
  | vertical i y => exact a.2.1.trans (eq_of_beq h)
  | horizontal j x => simp [atTwo] at h
  | corner x y => simp [atTwo] at h

/-- No premise about signs is needed for these pieces. -/
theorem done_atTwo (h : atTwo p = true) : Done z p := by
  intro m r _ hr a u ad
  obtain rfl := atTwo_applies h a
  exact Tri.excludes_three r hr _ _ ad.loss

#print axioms done_atTwo
end Erdos1020.Pocket
