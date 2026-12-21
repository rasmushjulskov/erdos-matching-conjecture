import Erdos1020General.SectionScale

/-! The scaled inequalities for large matching sizes use a single fixed
choice of prices. Sufficient conditions work all the way to the limit x = 0. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

def fixed : Hint := ⟨0,310000,750,25000,165000⟩

section
variable {α : Type} [Arithmetic α]
open scoped Arithmetic
open Arithmetic

def scaledCosts (a : Factors α) (v : Advice α) (e : α) : Tests α :=
  [sign (a.rateLine v e),sign (a.rateDist v e),sign (a.prodMargin v e)]

def wide (q : Data α) : Tests α :=
  let v : Advice α := fixed.read
  let a := Factors.params q
  let k := 12/25
  [sign v.t,sign v.dist,sign v.prod,sign a.theta,sign (1-2*a.xi),
   sign a.C,sign (1-a.b-a.C),sign a.start,sign (k-a.start)] ++
  ends a v a.start ++ ends a v 1 ++
  [sign (-a.top v k),sign (-a.top v 1)] ++ scaledCosts a v a.start ++ scaledCosts a v k

end

def runWide {α : Type} [Arithmetic α] (pos : α → Bool) (q : Data α) :=
  (wide q).all (fun t => pos t.1 || pos t.2)

noncomputable section
attribute [local instance] reals

theorem scaled_ok {a : Factors ℝ} {e : ℝ} {v : Advice ℝ} (s : Scale a) (l : e ≤ 1)
    (p : Good (scaledCosts a v e)) : Good (costs a v e) := by
  simp [Good,scaledCosts,sign] at p
  simp [Good,costs,sign]
  exact ⟨s.line p.1,s.dist l p.2.1,p.2.2⟩

theorem wide_ok {q : Data ℝ} (s : Scale (Factors.params q)) (p : Good (wide q)) :
    Test (Factors.params q) fixed.read := by
  let v : Advice ℝ := fixed.read
  let a := Factors.params q
  have t := p.both
  have m := t.1.both
  have f := m.1.both.1.both.1.both.1
  have le : a.start < cut := by
    have e : (cut-a.start,cut-a.start) ∈
        [sign v.t,sign v.dist,sign v.prod,sign a.theta,sign (1-2*a.xi),
          sign a.C,sign (1-a.b-a.C),sign a.start,sign (cut-a.start)] := by
      simp [sign]
    exact sub_pos.mp ((f _ e).elim id id)
  apply tests_ok (by decide : fixed.w ≤ 100)
  exact List.forall_mem_append.mpr
    ⟨List.forall_mem_append.mpr ⟨m.1,scaled_ok s (le.trans cut_lt).le m.2⟩,
      scaled_ok s cut_lt.le t.2⟩

variable {α : Type} [Arithmetic α] {R : α → ℝ → Prop} {p : Data α} {q : Data ℝ}

set_option maxHeartbeats 2000000 in
theorem wide_code (s : Sound R) (t : Related R p q) :
    mapped Link.code (@wide (Link R) (Link.via s) t.link) = wide p := by rfl

set_option maxHeartbeats 2000000 in
theorem wide_value (s : Sound R) (t : Related R p q) :
    mapped Link.value (@wide (Link R) (Link.via s) t.link) = @wide ℝ reals q := by rfl

theorem checked_wide {pos : α → Bool} (s : Sound R)
    (test : ∀ a x, R a x → pos a = true → 0 < x)
    (t : Related R p q) (ok : runWide pos p = true) : Good (wide q) := by
  rw [runWide,← wide_code s t] at ok
  rw [← wide_value s t]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
  have g := List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [Bool.or_eq_true] at g
  exact g.imp (test _ _ z.1.yes) (test _ _ z.2.yes)

open Parameters

theorem finish_wide {k r : ℕ} (hk : 4 ≤ k) (hr : 3 ≤ r)
    (ok : Good (wide (Traces.Pencil.Calc.form (exactInputs k r)))) : Finish ((k+1)*r-1) k r := by
  have s := scaling hk hr rfl
  rw [actual_eq (show 2 ≤ k by omega) hr rfl] at s
  exact finite_test (by omega) hr rfl (wide_ok s ok)

end

#print axioms wide_ok
#print axioms wide_code
#print axioms wide_value
#print axioms checked_wide
#print axioms finish_wide
end Erdos1020.Slice.Ordered.Sections
