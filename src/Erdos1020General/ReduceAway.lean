import Erdos1020General.ReduceRaw

/-! Integrate the distinct-label recursion after removing the observed upper row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def awayInject (P : ℕ → ℝ) (f : List ℕ → ℝ) : ℕ → List ℕ → List ℕ → ℝ
  | 0, _, q => f q
  | _+1, [], q => f q
  | k+1, i :: p, q =>
    P i * awayInject P f k p q - awayInject P f k p (i :: q) -
      Sampling.total (merge i p) (fun d => awayInject P f k d q)

def awayDraw (s N : ℕ) (P : ℕ → ℝ) (f : List ℕ → ℝ) (p : List ℕ) : ℝ :=
  Sampling.total (occupy p) fun d => inclusionProb N s d.length * awayInject P f d.length d []

def complementPower (P : ℕ → ℝ) (c : Fin n → ℝ) (X : Row n) (i : ℕ) :=
  P i - power c i X

variable {F : Row n → ℝ} {f : List ℕ → ℝ} {c : Fin n → ℝ}

theorem awayInject_eq (S : Finset (Row n)) (P : ℕ → ℝ)
    (hf : ∀ q, f q = avg S (fun X => F X * monomial c q X))
    (k : ℕ) (p q : List ℕ) :
    awayInject P f k p q = avg S (fun X =>
      F X * monomial c q X * inject (complementPower P c X) k p) := by
  induction k generalizing p q with
  | zero => simp only [awayInject,inject,mul_one,hf]
  | succ k ih =>
    cases p with
    | nil => simp only [awayInject,inject,mul_one,hf]
    | cons i p =>
      rw [awayInject]
      simp only [ih]
      rw [← avg_mul_left,← avg_sub,← avg_total S (merge i p)
        (fun X d => F X*monomial c q X*inject (complementPower P c X) k d),← avg_sub]
      refine avg_congr fun X _ => ?_
      rw [inject,mul_sub,total_scale,mono_cons,complementPower]
      ring

theorem awayDraw_eq (S : Finset (Row n)) (P : ℕ → ℝ)
    (hf : ∀ q, f q = avg S (fun X => F X * monomial c q X))
    (s N : ℕ) (p : List ℕ) :
    awayDraw s N P f p = avg S (fun X => F X * draw s N (complementPower P c X) p) := by
  simp only [awayDraw,draw,total_scale]
  rw [avg_total S (occupy p) (fun X d =>
    F X*(inclusionProb N s d.length*inject (complementPower P c X) d.length d))]
  refine total_congr _ fun d _ => ?_
  rw [awayInject_eq S P hf,← avg_mul_left]
  refine avg_congr fun X _ => ?_
  rw [show monomial c [] X = 1 by rfl]
  ring

def Book.away (v : Book n m r) (a : Tag) (p : List ℕ) :=
  awayDraw r (n-r) v.allPower (v.raw a) p

theorem Admissible.away (h : Admissible u z) (a : Tag) (f : Row n → ℝ)
    (ha : ∀ q, u.book.raw a q = ip r f (monomial u.c q)) (p : List ℕ) :
    u.book.away a p = ip r f (offMoment r u.c p) := by
  rw [Book.away,funext h.read_all,awayDraw_eq (space r (Fin n)) _
    (F := f) (c := u.c) ha]
  rfl

#print axioms awayInject_eq
#print axioms awayDraw_eq
#print axioms Admissible.away
end Erdos1020.Slice.Traces.Moments
