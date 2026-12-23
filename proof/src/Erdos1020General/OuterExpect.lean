import Erdos1020General.OuterHalf
import Erdos1020General.OuterCubic

/-! Expectation for the independent choice of a mark and an exterior row. All conditional identities remain on the finite slices. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

namespace Experiment

variable {l : ℕ} (b : Experiment l n) (r : ℕ)
variable (f g : Fin l → Row n → ℝ)

def ev (f : Fin l → Row n → ℝ) := avg b.D fun i => mean (r-1) (f i)

def both := b.D ×ˢ space (r-1) (Fin n)

theorem product : b.ev r f = avg (b.both r) (fun u => f u.1 u.2) := by
  simp only [ev,mean,avg,both,sum_product,card_product,Nat.cast_mul,← sum_div,div_div]
  rw [mul_comm]

theorem ev_swap : b.ev r f = mean (r-1) (fun X => avg b.D fun i => f i X) :=
  avg_swap _ _ _

theorem ev_rows (u : Row n → ℝ) (ne : b.D.Nonempty) :
    b.ev r (fun _ => u) = mean (r-1) u := avg_const ne _

theorem ev_marks (u : Fin l → ℝ) (hn : r-1 ≤ n) :
    b.ev r (fun i _ => u i) = avg b.D u := by
  have e : (space (r-1) (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  simp only [ev,mean,avg_const e]

theorem ev_add : b.ev r (fun i X => f i X + g i X) = b.ev r f + b.ev r g := by
  simp only [ev,mean,avg_add]

theorem ev_sub : b.ev r (fun i X => f i X - g i X) = b.ev r f - b.ev r g := by
  simp only [ev,mean,avg_sub]

theorem ev_mul (a : ℝ) : b.ev r (fun i X => a*f i X) = a*b.ev r f := by
  simp only [ev,mean,avg_mul_left]

theorem ev_right (a : ℝ) : b.ev r (fun i X => f i X*a) = b.ev r f*a := by
  simp only [ev,mean,avg_mul_right]

theorem ev_neg : b.ev r (fun i X => -(f i X)) = -(b.ev r f) := by
  simp only [ev,mean,avg_negate]

theorem ev_sq : (b.ev r (fun i X => f i X*g i X))^2 ≤
    b.ev r (fun i X => f i X^2)*b.ev r (fun i X => g i X^2) := by
  rw [product,product,product]
  exact cauchy (b.both r) (fun p => f p.1 p.2) (fun p => g p.1 p.2)

variable {b r f g}

theorem ev_mono (h : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), f i X ≤ g i X) :
    b.ev r f ≤ b.ev r g := avg_mono fun i hi => avg_mono (h i hi)

theorem ev_congr (h : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), f i X = g i X) :
    b.ev r f = b.ev r g := avg_congr fun i hi => avg_congr (h i hi)

theorem ev_nn (h : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), 0 ≤ f i X) : 0 ≤ b.ev r f :=
  div_nonneg (sum_nonneg fun i hi => div_nonneg (sum_nonneg (h i hi)) (by positivity)) (by positivity)

variable (b r)
def plus (i : Fin l) := goodPart b.a (b.S i)
def minus (i : Fin l) := badPart b.a (b.S i)
def value := b.ev r b.plus
def first := b.ev r (fun i X => lin b.a X*b.plus i X)
def mixed := b.ev r (fun i X => b.S i*(lin b.a X*b.plus i X))
def paid := b.ev r (fun i X => -(b.S i)*b.minus i X)
def skew := b.ev r (fun i X => lin b.a X*b.plus i X^2)
end Experiment

#print axioms Experiment.product
#print axioms Experiment.ev_sq
#print axioms Experiment.ev_mono
#print axioms Experiment.ev_congr
#print axioms Experiment.ev_nn
end Erdos1020.Slice.Traces.Outer
