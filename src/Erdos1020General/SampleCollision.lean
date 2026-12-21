import Erdos1020General.SampleDistinct

/-! Add one power sum to a product over distinct labels. A collision
merges its exponent with exactly one old exponent. Lists retain the
multiplicities of all such choices. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces.Sampling
variable {n : ℕ} {α β : Type*}

def total (p : List α) (f : α → ℝ) := (p.map f).sum

@[simp] theorem total_nil (f : α → ℝ) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (p : List α) (f : α → ℝ) :
    total (x :: p) f = f x + total p f := by simp [total]

theorem total_congr {f g : α → ℝ} (p : List α) (h : ∀ i ∈ p, f i = g i) :
    total p f = total p g := by rw [total,total,List.map_congr_left h]

theorem total_map (p : List α) (f : α → β) (g : β → ℝ) :
    total (p.map f) g = total p (fun x => g (f x)) := by simp [total,Function.comp_def]

theorem total_bind (p : List α) (f : α → List β) (g : β → ℝ) :
    total (p.flatMap f) g = total p (fun x => total (f x) g) := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.flatMap_cons,total_cons,← ih]
    simp [total]

theorem total_scale (p : List α) (f : α → ℝ) (b : ℝ) :
    b * total p f = total p (fun x => b*f x) := by
  induction p with
  | nil => simp
  | cons a p ih => rw [total_cons,mul_add,ih,total_cons]

theorem sum_total (T : Finset β) (p : List α) (f : β → α → ℝ) :
    (∑ i ∈ T, total p (f i)) = total p (fun a => ∑ i ∈ T, f i a) := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [total_cons,sum_add_distrib,ih]

theorem avg_total (T : Finset β) (p : List α) (f : β → α → ℝ) :
    avg T (fun i => total p (f i)) = total p (fun a => avg T (fun i => f i a)) := by
  simp only [avg,sum_total,div_eq_inv_mul,total_scale]

def merge (a : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | b :: p => ((a+b) :: p) :: (merge a p).map (List.cons b)

theorem merge_length (a : ℕ) (p : List ℕ) : ∀ q ∈ merge a p, q.length = p.length := by
  induction p with
  | nil => simp [merge]
  | cons b p ih =>
    intro q hq
    rw [merge,List.mem_cons] at hq
    rcases hq with rfl | v
    · rfl
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp v
    simp [ih q hq]

theorem collision (c : Fin n → ℝ) (a : ℕ) (p : List ℕ) (S : Row n) :
    power c a S * distinct c p S =
      distinct c (a :: p) S + total (merge a p) (fun q => distinct c q S) := by
  induction p generalizing S with
  | nil => simp [distinct,power,merge]
  | cons b p ih =>
    rw [swap c a b,merge,total_cons,total_map]
    simp only [distinct]
    rw [mul_sum,← sum_total S (merge a p)
      (fun i q => c i^b * distinct c q (S.erase i)),← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e : power c a S = c i^a + power c a (S.erase i) := by
      rw [power_erase hi]; ring
    rw [e,mul_left_comm (_ + _),add_mul,ih,
      ← total_scale (merge a p) (fun q => distinct c q (S.erase i)) (c i^b),pow_add]
    simp only [distinct]
    ring

#print axioms merge_length
#print axioms collision
end Erdos1020.Slice.Traces.Sampling
