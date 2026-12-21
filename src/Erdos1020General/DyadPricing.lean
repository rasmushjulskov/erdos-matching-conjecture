import Erdos1020General.DyadLimits

/-! All columns are charged once, apart from the two treated jointly. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Symbolic
noncomputable section

def subtotal (w : ℕ → ℝ) (i : ℕ) (l : List ℝ) :=
  ((l.zipIdx i).map fun x => w x.2 * x.1).sum

@[simp] theorem subtotal_cons (w : ℕ → ℝ) (i : ℕ) (x : ℝ) (l : List ℝ) :
    subtotal w i (x::l) = w i*x + subtotal w (i+1) l := by simp [subtotal]

@[simp] theorem subtotal_nil (w : ℕ → ℝ) (i : ℕ) : subtotal w i [] = 0 := by simp [subtotal]

theorem subtotal_range (w f : ℕ → ℝ) (l : List ℝ) (i : ℕ)
    (h : Slice.Traces.Moments.Align f i l) :
    subtotal w i l = ∑ j ∈ Finset.range l.length, w (i+j)*f (i+j) := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    have u : f i = x := by simpa using h 0 x (by simp)
    have v : Slice.Traces.Moments.Align f (i+1) l := by
      intro j y e
      rw [add_assoc,add_comm 1]
      exact h (j+1) y e
    rw [subtotal_cons,List.length_cons,Finset.sum_range_succ',ih (i+1) v]
    simp only [Nat.add_zero,u,add_assoc,Nat.add_comm 1]
    exact add_comm _ _

namespace Ceiling
variable {g : Grid} {t : Site g} {caps : Array ℕ}
    {a : List Ball} {r : List ℝ} {w : ℕ → ℝ}

theorem tail (i : ℕ) (h : List.Forall₂ (Captures t d) a r)
    (e : ∀ j, i ≤ j → j < i+r.length → |w j| ≤ (Score.get caps j : ℝ)) :
    Ceiling (Score.tailCost g.step d caps a i) (subtotal w i r) := by
  induction h generalizing i with
  | nil =>
    rw [subtotal_nil]
    exact zero
  | cons f h ih =>
    have w := e i le_rfl (by rw [List.length_cons]; omega)
    rw [subtotal_cons,Score.tailCost,List.zipIdx_cons,List.foldr_cons]
    refine (cost f w).add (ih (i+1) fun j a b => e j (by omega) ?_)
    rw [List.length_cons]
    omega

theorem strict {q : Score} (h : Ceiling q (n*x)) (e : q.passes = true) : x < 0 := by
  have v := Bool.and_eq_true_iff.mp e
  have k : (q.val:ℝ) < 0 := by exact_mod_cast of_decide_eq_true v.2
  by_contra! a
  exact (not_lt_of_ge (by positivity)) ((h v.1).trans_lt k)

theorem final (hn : 0 < n) (h : List.Forall₂ (Captures t d) a r)
    (one : w 0 = 1) (low : 1/(n:ℝ) ≤ w 4)
    (e : ∀ j < r.length, |w j| ≤ (Score.get caps j : ℝ))
    (ok : (Score.final g.step d n caps a).passes = true) :
    weighted w r < 0 := by
  cases h with
  | nil => simp [Score.final,Score.passes] at ok
  | cons h0 h =>
    cases h with
    | nil => simp [Score.final,Score.passes] at ok
    | cons h1 h =>
      cases h with
      | nil => simp [Score.final,Score.passes] at ok
      | cons h2 h =>
        cases h with
        | nil => simp [Score.final,Score.passes] at ok
        | cons h3 h =>
          cases h with
          | nil => simp [Score.final,Score.passes] at ok
          | cons h4 h =>
            have main := joint hn h0 h4 (e 4 (by simp)) low
            have first := tail (w := w) (caps := caps) 1
              (List.Forall₂.cons h1 (.cons h2 (.cons h3 .nil)))
              (fun j _ hj => e j (by simp only [List.length_cons,List.length_nil] at *; omega))
            have rest := tail (w := w) (caps := caps) 5 h
              (fun j _ hj => e j (by simp only [List.length_cons]; omega))
            have bound := main.add ((first.add rest).scale n)
            have ident (c x y z v : ℝ) (r : List ℝ) : (n:ℝ)*weighted w (c::x::y::z::v::r) =
                (n:ℝ)*(c+w 4*v) + n*(subtotal w 1 [x,y,z] + subtotal w 5 r) := by
              change (n:ℝ)*subtotal w 0 _ = _
              simp only [subtotal_cons,subtotal_nil,one,one_mul]
              norm_num
              ring
            rw [← ident] at bound
            exact strict bound ok

end Ceiling

end

#print axioms subtotal_range
#print axioms Ceiling.tail
#print axioms Ceiling.strict
#print axioms Ceiling.final
end Erdos1020.Dyad
