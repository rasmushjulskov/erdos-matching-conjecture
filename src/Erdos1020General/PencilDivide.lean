import Erdos1020General.PencilProduct

/-! Division by a varying parameter with explicit treatment of a possible zero divisor. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

/-- A quotient with a zero divisor must allow any result. This condition
prevents an uncertain denominator from passing the final positivity test. -/
structure Closed {α : Type} [A : Arithmetic α] (R : α → ℝ → Prop) : Prop extends Sound R where
  divide : ∀ {a b x y z}, R a x → R b y → (y ≠ 0 → z = x/y) → R (A.ratio a b) z

theorem scalar_divide (x u y v z t : ℝ)
    (e : y+t*v ≠ 0 → z = (x+t*u)/(y+t*v)) :
    ∃ c d w, (y ≠ 0 → c = x/y) ∧ (y ≠ 0 → d = x/y) ∧
      (y+t*v ≠ 0 → w = (u-d*v)/(y+t*v)) ∧ z = c+t*w := by
  by_cases a : y+t*v = 0
  · by_cases s : t = 0
    · have h : y = 0 := by simpa [s] using a
      exact ⟨z,z,0,by simp [h],by simp [h],fun h => False.elim (h a),by ring⟩
    exact ⟨x/y,x/y,(z-x/y)/t,fun _ => rfl,fun _ => rfl,
      fun h => False.elim (h a),by rw [mul_div_cancel₀ _ s]; ring⟩
  by_cases b : y = 0
  · have h : v ≠ 0 := fun p => a (by simp [b,p])
    exact ⟨z,u/v,0,by simp [b],by simp [b],
      fun _ => by rw [div_mul_cancel₀ _ h,sub_self,zero_div],by ring⟩
  refine ⟨x/y,x/y,(u-x/y*v)/(y+t*v),fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  rw [e a]
  field_simp
  ring

namespace Jet

variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop} {t : ℝ} {u : α}
variable {n : ℕ} {a b : Jet α n} {x y : ℝ}

theorem exact_quot (s : Closed R) (f : R u t) {z : ℝ}
    (l : captures R t n a x) (r : captures R t n b y) (e : y ≠ 0 → z = x/y) :
    captures R t n (quot u n a b) z := by
  induction n generalizing x y z with
  | zero => exact s.divide l r e
  | succ n ih =>
    rcases a with ⟨v,w⟩
    rcases b with ⟨c,d⟩
    obtain ⟨i,j,hi,hj,rfl⟩ := l
    obtain ⟨k,g,hk,hg,rfl⟩ := r
    obtain ⟨l,m,r,hl,hm,hr,hz⟩ := scalar_divide i j k g z t e
    exact ⟨l,r,s.divide hi hk hl,
      ih (exact_sub s.toSound hj (exact_scale s.toSound (s.divide hi hk hm) hg))
        (exact_cut s.toSound f (cons hk hg)) hr,hz⟩

theorem closed (s : Closed R) (f : R u t) (n : ℕ) :
    @Closed (Jet α n) (ops u n) (captures R t n) := by
  let _ : Arithmetic (Jet α n) := ops u n
  exact {
    number := fun i => exact_const s.toSound (s.number i) _ _
    plus := exact_add s.toSound
    minus := exact_sub s.toSound
    times := exact_prod s.toSound f
    ratio := fun l r => exact_quot s f l r (fun _ => rfl)
    opposite := fun h => exact_map (f := Neg.neg) s.opposite (fun _ _ => by ring) h
    square := fun h => by rw [sq]; exact exact_prod s.toSound f h h
    divide := exact_quot s f }

end Jet

#print axioms scalar_divide
#print axioms Jet.exact_quot
#print axioms Jet.closed
end Erdos1020.Slice.Traces.Pencil.Calc
