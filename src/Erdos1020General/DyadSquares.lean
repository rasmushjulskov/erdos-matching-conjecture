import Erdos1020General.DyadDots

/-! The unscaled row weights at every point are six free multipliers followed by Gram blocks. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice.Certificate Slice.Traces.Moments Slice.Traces.Moments.Code
noncomputable section

namespace Hints

variable {g : Grid} (t : Site g) (d : ℕ)

def realBlocks (t : Site g) (d : ℕ) : List ℕ → List (Array Digits) → List ℝ
  | [],_ => []
  | n::l,rs =>
    block t d (rs.headD #[]) n n ++ realBlocks t d l rs.tail

def freeValues (t : Site g) (d : ℕ) (h : Hints) :=
  (List.range 6).map (fun i => value t d (h.free[i]?.getD []))

def realWeights (t : Site g) (d : ℕ) (ds : List ℕ) (h : Hints) :=
  freeValues t d h ++ realBlocks t d ds h.matrices

def atSite (t : Site g) (d : ℕ) (ds : List ℕ) (h : Hints) (i : ℕ) :=
  (realWeights t d ds h)[i]?.getD 0

theorem represents {w : ℕ → ℝ} {o n : ℕ} (r : Array Digits)
    (h : Align w o (block t d r n n)) :
    Represents w o n (realMatrix t d r n) := by
  intro i j le
  rw [matrix.lower _ _ _ _ _ le,← piece_eq t d r n i j le]
  exact h _ _ (block_at t d r n n i.val j.val i.isLt le)

theorem real_factored {w : ℕ → ℝ} {o : ℕ} {ds : List ℕ} {rs : List (Array Digits)}
    (h : Align w o (realBlocks t d ds rs)) : Factored w o ds := by
  induction ds generalizing o rs with
  | nil => trivial
  | cons n ds ih =>
    rw [realBlocks] at h
    obtain ⟨v,u⟩ := h.split
    rw [block_length] at u
    rw [Factored]
    exact ⟨⟨_,represents t d _ v⟩,ih u⟩

theorem factored (ds : List ℕ) (h : Hints) : Factored (atSite t d ds h) 6 ds := by
  have hh : Align (atSite t d ds h) 0 (realWeights t d ds h) := by
    intro i x e
    simp [atSite,e]
  rw [realWeights] at hh
  have v := hh.split.2
  rw [freeValues,List.length_map,List.length_range,Nat.zero_add] at v
  exact real_factored t d v

theorem blocks_ok (room : g.step = 1 ∨ d+d < g.step)
    (ds : List ℕ) (rs : List (Array Digits)) :
    List.Forall₂ (Rep t (d+d)) (blocks g.step d ds rs) (realBlocks t d ds rs) := by
  induction ds generalizing rs with
  | nil => exact .nil
  | cons n ds ih =>
    rw [blocks,realBlocks]
    exact Tape.concat (lower_ok t d room _ _ _) (ih _)

theorem weights_ok (room : g.step = 1 ∨ d+d < g.step) (ds : List ℕ) (h : Hints) :
    Across (Rep t (d+d)) (h.weights g.step d ds) (realWeights t d ds h).toArray := by
  simp only [Across,weights,realWeights,freeValues,List.toList_toArray]
  exact Tape.concat (Tape.maps (fun i =>
    (digit_ok t d (h.free[i]?.getD [])).weaken (by omega)) _) (blocks_ok t d room _ _)

theorem read_weight (room : g.step = 1 ∨ d+d < g.step)
    (ds : List ℕ) (h : Hints) (i : ℕ) :
    Rep t (d+d) (read (h.weights g.step d ds) i) (atSite t d ds h i) := by
  simpa only [read,atSite,List.getElem?_toArray] using
    (weights_ok t d room ds h).read (Rep.zero t (d+d)) i

end Hints

end

#print axioms Hints.real_factored
#print axioms Hints.factored
#print axioms Hints.weights_ok
#print axioms Hints.read_weight
end Erdos1020.Dyad
