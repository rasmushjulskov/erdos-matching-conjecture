import Erdos1020General.SampleCollision

/-! A recursive alternative to partition inversion in the sampling
calculation. The formula only needs the sizes and population powers. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Sampling
variable {n s : ℕ} {S : Row n}

def occupy : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: p => (occupy p).flatMap (fun q => (a :: q) :: merge a q)

def monomial (c : Fin n → ℝ) (p : List ℕ) (X : Row n) :=
  (p.map (fun d => power c d X)).prod

theorem expansion (c : Fin n → ℝ) (p : List ℕ) (X : Row n) :
    monomial c p X = total (occupy p) (fun q => distinct c q X) := by
  induction p with
  | nil => simp [monomial,occupy,distinct]
  | cons a p ih =>
    have e : monomial c (a :: p) X = power c a X * monomial c p X := by
      simp only [monomial,List.map_cons,List.prod_cons]
    rw [e,ih,total_scale,occupy,total_bind]
    refine total_congr _ fun q _ => ?_
    rw [total_cons,collision]

/-- Invert the collision identity. The recursion depth only needs to
be the length of the list of occupied labels. -/
def inject (P : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, a :: p => P a * inject P k p - total (merge a p) (inject P k)

theorem inject_works (c : Fin n → ℝ) (S : Row n) (k : ℕ) (p : List ℕ) (hp : p.length ≤ k) :
    inject (fun d => power c d S) k p = distinct c p S := by
  induction k generalizing p with
  | zero =>
    have h : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [h,inject,distinct]
  | succ k ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      have t : p.length ≤ k := Nat.le_of_succ_le_succ hp
      have e : total (merge a p) (inject (fun d => power c d S) k) =
          total (merge a p) (fun q => distinct c q S) :=
        total_congr _ fun q hq => ih q (by rw [merge_length a p q hq]; exact t)
      rw [inject,ih p t,e,collision,add_sub_cancel_right]

def draw (s N : ℕ) (P : ℕ → ℝ) (p : List ℕ) : ℝ :=
  total (occupy p) fun q => inclusionProb N s q.length * inject P q.length q

theorem sample (hs : s ≤ S.card) (c : Fin n → ℝ) (p : List ℕ) :
    avg (layer s S) (monomial c p) =
      draw s S.card (fun d => power c d S) p := by
  rw [avg_congr (fun X _ => expansion c p X),avg_total (layer s S) (occupy p)
    (fun X q => distinct c q X),draw]
  refine total_congr _ fun q _ => ?_
  rw [inject_works c S _ _ le_rfl]
  exact distinct_mean hs c q

theorem sample_product {ι : Type*} (hs : s ≤ S.card) (c : Fin n → ℝ)
    (d : ι → ℕ) (p : Finset ι) :
    avg (layer s S) (powers c d p) =
      draw s S.card (fun j => power c j S) (p.toList.map d) := by
  rw [← sample hs]
  refine avg_congr fun X _ => ?_
  simp only [monomial,List.map_map,prod_map_toList,Function.comp_def,powers]

theorem off (T X : Row n) (c : Fin n → ℝ) (p : List ℕ)
    (hx : X ⊆ T) (hs : s ≤ (T \ X).card) :
    K s T (monomial c p) X =
      draw s (T.card-X.card) (fun d => power c d T-power c d X) p := by
  rw [K,sample hs,card_sdiff_of_subset hx]
  simp_rw [power_diff hx]

#print axioms expansion
#print axioms inject_works
#print axioms sample
#print axioms sample_product
#print axioms off
end Erdos1020.Slice.Traces.Sampling
