import Erdos1020General.DyadInverse
import Erdos1020General.DyadChain

/-! Check the arrays of shared products using their lists of factors. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Slice.Traces.Moments.Code

def Across (R : α → β → Prop) (a : Array α) (b : Array β) :=
  List.Forall₂ R a.toList b.toList

namespace Across

variable {a : Array α} {b : Array β} {R : α → β → Prop}

theorem maps (l : Array K) {u : K → α} {v : K → β}
    (h : ∀ i, R (u i) (v i)) : Across R (l.map u) (l.map v) := by
  simpa only [Across,Array.toList_map] using Tape.maps h l.toList

theorem read (h : Across R a b) {u : α} {v : β} (hv : R u v) (i : ℕ) :
    R (a[i]?.getD u) (b[i]?.getD v) := by
  simpa using Tape.readAt (show List.Forall₂ R a.toList b.toList from h) hv i

theorem push (h : Across R a b) {u : α} {v : β} (hv : R u v) :
    Across R (a.push u) (b.push v) := by
  rw [Across,Array.toList_push,Array.toList_push]
  exact Tape.concat h (.cons hv .nil)

theorem lift {γ δ : Type} {S : γ → δ → Prop} (h : Across R a b)
    {f : α → γ} {k : β → δ} (step : ∀ x y, R x y → S (f x) (k y)) :
    Across S (a.map f) (b.map k) := by
  rw [Across,Array.toList_map,Array.toList_map]
  unfold Across at h
  generalize a.toList = xs, b.toList = ys at *
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (step _ _ h) ih

theorem zip {γ δ η θ : Type} {S : γ → δ → Prop} {T : η → θ → Prop}
    {c : Array γ} {d : Array δ} (h : Across R a b) (p : Across S c d)
    {f : α → γ → η} {k : β → δ → θ}
    (step : ∀ x y u v, R x y → S u v → T (f x u) (k y v)) :
    Across T (Array.zipWith f a c) (Array.zipWith k b d) := by
  rw [Across,Array.toList_zipWith,Array.toList_zipWith]
  unfold Across at h p
  suffices ∀ {l r w z}, List.Forall₂ R l r → List.Forall₂ S w z →
      List.Forall₂ T (List.zipWith f l w) (List.zipWith k r z) from this h p
  intro l r w z m n
  induction m generalizing w z with
  | nil => simp only [List.zipWith_nil_left]; exact .nil
  | cons h _ ih =>
    cases n with
    | nil => exact .nil
    | cons h' n => exact .cons (step _ _ _ _ h h') (ih n)

end Across

namespace Chain

variable {g : Grid} {t : Site g} {v : ℕ → Ball} {u : ℕ → ℝ}

theorem run_ok (one : α) (one' : β) {R : α → β → Prop} (ho : R one one')
    (left : ℕ → α → α) (right : ℕ → β → β)
    (step : ∀ i x y, R x y → R (left i x) (right i y)) (c : Chain) :
    Across R (run one left c) (run one' right c) := by
  have aux (l : List (ℕ × ℕ)) (a : Array α) (b : Array β) (h : Across R a b) :
      Across R (l.foldl (row one left) a) (l.foldl (row one' right) b) := by
    induction l generalizing a b with
    | nil => exact h
    | cons p l ih =>
      rw [List.foldl_cons,List.foldl_cons]
      exact ih _ _ (h.push (step _ _ _ (h.read ho p.2)))
  have h := aux c.nodes #[one] #[one'] (.cons ho .nil)
  exact Across.maps _ (h.read ho)

theorem evaluate_ok {c : Chain} {l : Array (List ℕ)} (q : compile l = some c)
    (h : ∀ i, Contains t (v i) (u i)) :
    Across (Contains t) (c.evaluate g v) (l.map fun r => (r.map u).prod) := by
  have e : c.run [] List.cons = l := by
    unfold compile at q
    dsimp only at q
    split at q
    · rename_i e; cases q; exact e
    contradiction
  let R (a : Ball) (r : List ℕ) := Contains t a (r.map u).prod
  have w : R (Ball.literal 1) [] := by simpa [R] using Contains.literal t 1
  have y (i : ℕ) (x : Ball) (r : List ℕ) (a : R x r) :
      R (Ball.product g (v i) x) (i::r) := by
    unfold R at *
    rw [List.map_cons,List.prod_cons]
    exact (h i).product a
  have z := run_ok _ _ w _ _ y c
  rw [e] at z
  simpa only [Array.map_id_fun,id_eq,evaluate] using
    (z.lift (S := Contains t) (f := id) (k := fun r => (r.map u).prod)
      (fun _ _ h => h))

end Chain

#print axioms Across.maps
#print axioms Across.read
#print axioms Across.lift
#print axioms Across.zip
#print axioms Chain.run_ok
#print axioms Chain.evaluate_ok
end Erdos1020.Dyad
