import Erdos1020General.SectionChecks

/-! Transfer the two projections of a single run to any sound arithmetic. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

def mapped {α β : Type} (f : α → β) (l : Tests α) : Tests β :=
  l.map (fun x => (f x.1,f x.2))

section
variable {α : Type} [Arithmetic α] {R : α → ℝ → Prop} {p : Data α} {q : Data ℝ}
variable {h : Hint}

set_option maxHeartbeats 2000000 in
theorem extract_a (s : Sound R) (t : Related R p q) (h : Hint) :
    mapped Link.code (@tests (Link R) (Link.via s) t.link h) = tests p h := by rfl

set_option maxHeartbeats 2000000 in
theorem extract_b (s : Sound R) (t : Related R p q) (h : Hint) :
    mapped Link.value (@tests (Link R) (Link.via s) t.link h) = @tests ℝ reals q h := by rfl

attribute [local instance] reals

theorem passes_ok {pos : α → Bool} (s : Sound R)
    (test : ∀ a x, R a x → pos a = true → 0 < x)
    (t : Related R p q) (ok : passes pos p h = true) :
    Test (Factors.params q) h.read := by
  rw [passes,Bool.and_eq_true,decide_eq_true_eq,← extract_a s t] at ok
  apply tests_ok ok.1
  rw [← extract_b s t]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have g := List.all_eq_true.mp ok.2 _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [Bool.or_eq_true] at g
  exact g.imp (test _ _ z.1.yes) (test _ _ z.2.yes)

end

#print axioms extract_a
#print axioms extract_b
#print axioms passes_ok
end Erdos1020.Slice.Ordered.Sections
