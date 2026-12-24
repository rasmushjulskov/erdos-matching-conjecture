import Erdos1020General.OuterShape
import Erdos1020General.JointMoment
import Erdos1020General.ClipFinite

/-! Compute norms and the mean cost of deletion for a constant minus a disjoint test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {Y : Row n} {t : ℕ}

def increment (g : Row n → ℝ) (X Y : Row n) := g X-extend Y g

def cut (t : ℕ) (g : Row n → ℝ) :=
  cutScale n t*JointAvg t (fun X Y => increment g X Y ^ 2)

def residual (r : ℕ) (c a : ℝ) (f : Row n → ℝ) (X : Row n) := c-K r univ f X/a

theorem cut_eq (ht : 1 ≤ t) (hn : t ≤ n) (f : Row n → ℝ) :
    cut t f = cutScale n t * (ip t f f-ip (t-1) (fun Y => extend Y f) (fun Y => extend Y f)) := by
  have v : JointAvg t (fun X Y => f X*extend Y f) =
      ip (t-1) (fun Y => extend Y f) (fun Y => extend Y f) := by
    rw [couples ht hn]
    simp only [extend,avg_mul_right,ip,dot,space]
  simp only [cut,increment,sub_sq,mul_assoc,JointAvg.add,JointAvg.sub,
    JointAvg.scale,v,JointAvg.upper,JointAvg.lower hn]
  unfold ip dot mean
  simp only [sq]
  ring

theorem cut_K (ht : 1 ≤ t) (room : r+t ≤ n) (f : Row n → ℝ) :
    cut t (K r univ f) = cutScale n t*(ip t (K r univ f) (K r univ f)-
      ip (t-1) (K r univ f) (K r univ f)) := by
  rw [cut_eq ht (by omega)]
  congr 2
  refine avg_congr fun Y hy => ?_
  have h : 1+r ≤ Yᶜ.card := by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hy).2]; omega
  dsimp only
  rw [extend_K h]

theorem cut_residual (ht : 1 ≤ t) (hn : t ≤ n) (r : ℕ) (c a : ℝ) (f : Row n → ℝ) :
    cut t (residual r c a f) = cut t (K r univ f)/a^2 := by
  have e : JointAvg t (fun X Y => increment (residual r c a f) X Y ^ 2) =
      JointAvg t (fun X Y => (1/a^2)*increment (K r univ f) X Y ^ 2) := by
    refine JointAvg.congr fun X hx Y hy => ?_
    have h : 1 ≤ Yᶜ.card := by
      rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hy).2]
      omega
    unfold increment residual extend
    rw [avg_sub,avg_const (powersetCard_nonempty.mpr h),price_div]
    ring
  rw [cut,cut,e,JointAvg.scale]
  ring

theorem norm_residual (room : r+t ≤ n) (c a : ℝ) (f : Row n → ℝ)
    (h : mean r f = 0) :
    ip t (residual r c a f) (residual r c a f) = c^2+ip t (K r univ f) (K r univ f)/a^2 := by
  have h' : (univ : Row n).card = n := by simp
  have z : avg (space t (Fin n)) (K r univ f) = 0 :=
    (avg_disj_marginal _ t r (by omega) _).trans h
  have e : (space t (Fin n)).Nonempty := powersetCard_nonempty.mpr (by omega)
  simp only [ip,dot,residual,← sq,sub_sq,div_pow,avg_add,avg_sub,avg_mul_left,price_div,
    z,zero_div,mul_zero,sub_zero,avg_const e]

#print axioms cut_eq
#print axioms cut_K
#print axioms cut_residual
#print axioms norm_residual
end Erdos1020.Slice.Traces.Outer
