import Erdos1020General.StampCatalog

/-! The numerical statement needed at each address. It uses the layout of the
representative, with the parameters and width of the actual address. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket
noncomputable section

def Receipt (l : Atlas.Layouts) (z : Region) (p : Spot) : Prop :=
  ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r z (l (Atlas.root p.area z) z)

namespace Receipt
variable {l : Atlas.Layouts} {z : Region} {p : Spot} {i j : ℕ} {t : Layout}

theorem fixed (h : Strict i j z (l (Atlas.root (Spot.fixed i j).area z) z)) :
    Receipt l z (.fixed i j) := by
  intro m r _ _ e
  obtain ⟨rfl,rfl⟩ := e
  exact h

theorem via (eq : t = l (Atlas.root p.area z) z)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r z t) :
    Receipt l z p := by
  subst t
  exact s

theorem done (h : Receipt l z p) (e : Atlas.Correct l) (hz : z ≠ .high) :
    Done z p :=
  Aligned.done (e.aligned p.area hz) h

theorem done_in (h : Receipt l z p) (a : Aligned p.area z (l (Atlas.root p.area z) z)) :
    Done z p := Aligned.done a h

theorem low (c : Atlas.Catalog) (e : Atlas.root p.area .low = .grid)
    (s : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r .low Archive.Low.layout) :
    Receipt c.layouts .low p :=
  via (by rw [e]; rfl) s

theorem low_fixed (c : Atlas.Catalog) (e : Atlas.root (Spot.fixed i j).area .low = .grid)
    (s : Strict i j .low Archive.Low.layout) :
    Receipt c.layouts .low (.fixed i j) := by
  apply fixed
  rw [e]
  exact s

def lowGroup : List Spot := Pieces.book .grid .low ++ Pieces.book .x .low ++ Pieces.book .y .low

theorem low_size : lowGroup.length = 774 := by decide +kernel

theorem low_root (h : p ∈ lowGroup) : Atlas.root p.area .low = .grid := by
  have g (a : Wire.Area) (w : p ∈ Pieces.book a .low) : p.area = a := by
    rw [← Pieces.covers .low (by intro h; cases h)] at w
    exact of_decide_eq_true (List.mem_filter.mp w).2
  rcases List.mem_append.mp h with e|e
  · rcases List.mem_append.mp e with f|f
    · rw [g _ f]; rfl
    · rw [g _ f]; rfl
  · rw [g _ e]; rfl

theorem low_done (c : Atlas.Catalog) (h : p ∈ lowGroup)
    (s : Receipt c.layouts .low p) : Done .low p := by
  apply s.done_in
  rw [low_root h]
  exact Atlas.low _ (low_root h)

end Receipt
end
#print axioms Receipt.fixed
#print axioms Receipt.done
#print axioms Receipt.low_size
#print axioms Receipt.low_done
end Erdos1020.Stamp
