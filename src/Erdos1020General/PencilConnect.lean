import Erdos1020General.PencilProgram

/-! The arithmetic program computes the signs in the preceding matrix theorem. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

noncomputable section
open Parameters

def form (q : Inputs) : Data ℝ := ⟨q.x,q.y,q.b,q.B,q.change⟩

def signs (q : Inputs) (z : ℝ) :=
  let a := table q z
  let s := atScore q z
  [a.p.a,a.p.det,(a.mCost s).a,(a.mCost s).det,(a.W s).schur.a,
    (a.D0 s).schur.a,(a.D0 s).lastMinor,(a.V s).schur.a,(a.V s).lastMinor,a.beta,a.gamma,a.eta s]

def finish (q : Inputs) :=
  let (a,b,c,d,e,f,g) := coefficients (priceTest q 0) (priceTest q (1/3))
    (priceTest q (2/3)) (priceTest q 1)
  [a,b,c,d,e,f,g]

set_option maxHeartbeats 1500000 in
theorem step_eq (q : Inputs) (z : ℝ) :
    @step ℝ reals (form q) z = (signs q z, priceTest q z) := by rfl

theorem middle_eq (a b c d : ℝ) :
    @middle ℝ reals a b c d =
      (let (u,v,w,x,y,z,t) := coefficients a b c d
       [u,v,w,x,y,z,t]) := by rfl

theorem program_eq (q : Inputs) :
    @program ℝ reals (form q) = signs q 0 ++ signs q 1 ++ finish q := by
  simp only [program,step_eq,middle_eq]
  rfl

theorem endpoint {q : Inputs} {z : ℝ} (h : ∀ x ∈ signs q z, 0 < x) :
    (table q z).Strict (atScore q z) := by
  simp only [signs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩ := h
  exact ⟨⟨a,b⟩,⟨c,d⟩,e,f,g,i,j,k,l,m⟩

theorem last {q : Inputs} (h : ∀ x ∈ finish q, 0 < x) :
    passes (priceTest q 0) (priceTest q (1/3)) (priceTest q (2/3)) (priceTest q 1) := by
  unfold finish at h
  unfold passes
  generalize coefficients (priceTest q 0) (priceTest q (1/3))
    (priceTest q (2/3)) (priceTest q 1) = t at *
  rcases t with ⟨a,b,c,d,e,f,g⟩
  simpa using h

theorem by_reals (q : Inputs) (h : ∀ x ∈ @program ℝ reals (form q), 0 < x) : Signs q := by
  rw [program_eq] at h
  simp only [List.forall_mem_append] at h
  exact ⟨endpoint h.1.1,endpoint h.1.2,last h.2⟩

section
variable {α : Type} [Arithmetic α] {R : α → ℝ → Prop} {p : Data α} {q : Data ℝ}

set_option maxHeartbeats 2000000 in
theorem extract_code (s : Sound R) (h : Related R p q) :
    (@program (Link R) (Link.via s) h.link).map Link.code = program p := by rfl

set_option maxHeartbeats 2000000 in
theorem extract_value (s : Sound R) (h : Related R p q) :
    (@program (Link R) (Link.via s) h.link).map Link.value = @program ℝ reals q := by rfl

theorem check_sound {q : Inputs} {pos : α → Bool} (s : Sound R)
    (test : ∀ a x, R a x → pos a = true → 0 < x)
    (h : Related R p (form q)) (ok : check pos p = true) : Signs q := by
  apply by_reals
  rw [← extract_value s h]
  rw [check,← extract_code s h] at ok
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact test _ _ t.yes (List.all_eq_true.mp ok _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

end
end

#print axioms step_eq
#print axioms program_eq
#print axioms by_reals
#print axioms extract_code
#print axioms extract_value
#print axioms check_sound
end Erdos1020.Slice.Traces.Pencil.Calc
