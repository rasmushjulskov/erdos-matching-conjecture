import Erdos1020General.MomentSign

/-! Expanding the product of power sums when a single label is inserted. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

abbrev Parts := List ℕ × List ℕ

def divide : List ℕ → List Parts
  | [] => [([],[])]
  | a :: xs => (divide xs).map (fun p => (a :: p.1,p.2)) ++
    (divide xs).map (fun p => (p.1,a :: p.2))

theorem total_append {α : Type*} (p q : List α) (f : α → ℝ) :
    Sampling.total (p++q) f = Sampling.total p f + Sampling.total q f := by simp [Sampling.total]

theorem total_add {α : Type*} (p : List α) (f g : α → ℝ) :
    Sampling.total p (fun a => f a + g a) = Sampling.total p f + Sampling.total p g := by
  induction p with
  | nil => simp
  | cons a t ih => rw [total_cons,ih,total_cons,total_cons]; ring

theorem total_joint {α : Type*} (p : List α) (r : ℕ) (f : α → Row n → Row n → ℝ) :
    JointAvg r (fun X Y => Sampling.total p fun a => f a X Y) =
      Sampling.total p fun a => JointAvg r (f a) := by
  induction p with
  | nil => simp [JointAvg,avg]
  | cons a t ih => simp only [total_cons,JointAvg.add,ih]

theorem mono_cons (c : Fin n → ℝ) (p : List ℕ) (d : ℕ) (X : Row n) :
    monomial c (d::p) X = power c d X * monomial c p X := by simp [monomial]

theorem mono_append (c : Fin n → ℝ) (p q : List ℕ) (X : Row n) :
    monomial c (p++q) X = monomial c p X * monomial c q X := by simp [monomial]

theorem mono_perm (c : Fin n → ℝ) {p q : List ℕ} (h : p.Perm q) (X : Row n) :
    monomial c p X = monomial c q X := (h.map _).prod_eq

theorem power_change (c : Fin n → ℝ) {X Y : Row n} (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) (j : ℕ) :
    power c j X = power c j Y + diff c X Y ^ j := by
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hy
  have t : (X \ Y).card = 1 := by
    rw [card_sdiff_of_subset le,(mem_powersetCard.mp hx).2,sz]; omega
  obtain ⟨i,hi⟩ := card_eq_one.mp t
  have v : insert i Y = X := by rw [← singleton_union,← hi,sdiff_union_of_subset le]
  have no : i ∉ Y := (mem_sdiff.mp (show i ∈ X \ Y by rw [hi]; simp)).2
  rw [← v,power_insert no,diff,lin,sum_insert no,lin]
  ring

theorem mono_change (c : Fin n → ℝ) {X Y : Row n} (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) (p : List ℕ) :
    monomial c p X =
      Sampling.total (divide p) fun a => monomial c a.1 Y * diff c X Y ^ a.2.sum := by
  induction p with
  | nil => simp [monomial,divide]
  | cons j p ih =>
    rw [mono_cons,power_change c hr hx hy,ih,add_mul,total_scale,total_scale,divide,
      total_append,total_map,total_map]
    simp only [mono_cons,List.sum_cons,pow_add,mul_assoc]
    congr 1
    refine total_congr _ fun a _ => ?_
    ring

theorem joint_change (c : Fin n → ℝ) (hr : 1 ≤ r) (p : List ℕ) (j : ℕ)
    (w : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => w X Y * (monomial c p X * diff c X Y ^ j)) =
      Sampling.total (divide p) fun a =>
        JointAvg r (fun X Y => w X Y * (monomial c a.1 Y * diff c X Y ^ (j+a.2.sum))) := by
  rw [← total_joint]
  refine JointAvg.congr fun X hx Y hy => ?_
  rw [mono_change c hr hx hy,mul_comm _ (diff c X Y ^ j),total_scale,total_scale]
  refine total_congr _ fun a _ => ?_
  rw [pow_add]
  ring

theorem empty_branch (p : List ℕ) (f : List ℕ → ℝ) :
    Sampling.total (divide p) (fun a => if a.2 = [] then f a.1 else 0) = f p := by
  induction p generalizing f with
  | nil => simp [divide]
  | cons j p ih =>
    rw [divide,total_append,total_map,total_map,ih (fun u => f (j::u))]
    simp [Sampling.total]

#print axioms power_change
#print axioms mono_change
#print axioms joint_change
#print axioms empty_branch
end Erdos1020.Slice.Traces.Moments
