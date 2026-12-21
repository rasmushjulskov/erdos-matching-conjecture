import Erdos1020General.PencilJet

/-! Horner evaluation, removal of a degree and the multiplication rule. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

namespace Jet

variable {α : Type} [A : Arithmetic α] {R : α → ℝ → Prop} {t : ℝ} {u : α}
variable {n : ℕ} {a b : Jet α n} {x y : ℝ}

theorem exact_const (s : Sound R) {v : α} (e : R v x) (t : ℝ) (n : ℕ) :
    captures R t n (const v n) x := by
  induction n generalizing v x with
  | zero => exact e
  | succ n ih =>
    have h : R (A.number 0) 0 := s.number 0
    exact ⟨x,0,e,ih h,by ring⟩

omit A in
theorem exact_map {p : α → α} {f : ℝ → ℝ}
    (h : ∀ {i a}, R i a → R (p i) (f a)) (e : ∀ i j, f (i+t*j) = f i+t*f j)
    (b : captures R t n a x) : captures R t n (map p n a) (f x) := by
  induction n generalizing x with
  | zero => exact h b
  | succ n ih =>
    rcases a with ⟨v,w⟩
    obtain ⟨i,j,k,l,rfl⟩ := b
    exact ⟨f i,f j,h k,ih l,e i j⟩

omit A in
theorem exact_zip {p : α → α → α} {f : ℝ → ℝ → ℝ}
    (h : ∀ {i j a b}, R i a → R j b → R (p i j) (f a b))
    (e : ∀ i j v w, f (i+t*j) (v+t*w) = f i v+t*f j w)
    (l : captures R t n a x) (r : captures R t n b y) :
    captures R t n (zip p n a b) (f x y) := by
  induction n generalizing x y with
  | zero => exact h l r
  | succ n ih =>
    rcases a with ⟨a₀,a₁⟩
    rcases b with ⟨c,d⟩
    obtain ⟨i,j,hi,hj,rfl⟩ := l
    obtain ⟨v,w,hv,hw,rfl⟩ := r
    exact ⟨f i v,f j w,h hi hv,ih hj hw,e i j v w⟩

theorem exact_scale (s : Sound R) {v : α} (e : R v x) (h : captures R t n a y) :
    captures R t n (map (A.times v) n a) (x*y) :=
  exact_map (f := (x*·)) (fun k => s.times e k) (fun _ _ => by ring) h

theorem exact_add (s : Sound R) (h : captures R t n a x) (e : captures R t n b y) :
    captures R t n (zip A.plus n a b) (x+y) :=
  exact_zip (f := (· + ·)) s.plus (fun _ _ _ _ => by ring) h e

theorem exact_sub (s : Sound R) (h : captures R t n a x) (e : captures R t n b y) :
    captures R t n (zip A.minus n a b) (x-y) :=
  exact_zip (f := (· - ·)) s.minus (fun _ _ _ _ => by ring) h e

theorem exact_eval (s : Sound R) (f : R u t) (h : captures R t n a x) :
    R (eval u n a) x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rcases a with ⟨v,w⟩
    obtain ⟨i,j,k,l,rfl⟩ := h
    exact s.plus k (s.times f (ih l))

theorem exact_cut (s : Sound R) (f : R u t) {v : Jet α (n+1)}
    (h : captures R t (n+1) v x) : captures R t n (cut u n v) x := by
  induction n generalizing x with
  | zero =>
    rcases v with ⟨v,w⟩
    exact exact_eval s f h
  | succ n ih =>
    rcases v with ⟨v,w⟩
    obtain ⟨i,j,k,l,rfl⟩ := h
    exact ⟨i,j,k,ih l,rfl⟩

theorem exact_prod (s : Sound R) (f : R u t)
    (l : captures R t n a x) (r : captures R t n b y) :
    captures R t n (prod u n a b) (x*y) := by
  induction n generalizing x y with
  | zero => exact s.times l r
  | succ n ih =>
    rcases a with ⟨v,w⟩
    rcases b with ⟨c,d⟩
    obtain ⟨i,j,hi,hj,rfl⟩ := l
    obtain ⟨k,g,hk,hg,rfl⟩ := r
    exact ⟨i*k,i*g+j*(k+t*g),s.times hi hk,exact_add s (exact_scale s hi hg)
      (ih hj (exact_cut s f (cons hk hg))),by ring⟩

end Jet

#print axioms Jet.exact_const
#print axioms Jet.exact_eval
#print axioms Jet.exact_cut
#print axioms Jet.exact_prod
end Erdos1020.Slice.Traces.Pencil.Calc
