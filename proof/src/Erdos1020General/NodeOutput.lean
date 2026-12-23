import Erdos1020General.NodeRates
import Erdos1020General.NodeUniform

/-! The rounded table bounds the finite price at zero, its two slopes and its third difference. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Table
variable {a : Input} {p : Data}

theorem den_left (p : Data) (i : ℕ) : 0 < 0-p.d+p.base i := (p.left (le_refl (0:ℝ))).den i
theorem den_right (p : Data) (i : ℕ) : 0 < 0+p.C+p.base i := (p.right (le_refl (0:ℝ))).den i

theorem Dom.total {x : List ℝ} {l : List ℕ} {n : ℕ} (h : Dom (fun i => p.term i x) 0 l)
    (e : l.length = n+1) : p.dd n x ≤ (l.sum:ℝ)/Q := by
  have t := h.sum
  rw [e] at t
  apply le_trans (le_of_eq _) t
  exact sum_congr rfl fun i _ => by rw [zero_add]

theorem next {x : ℝ} {I R : ℕ → ℕ} (d : ∀ i, 0 < x+p.base i)
    (inv : ∀ i, 1/(x+p.base i) ≤ (I i:ℝ)/Q)
    (rat : ∀ i, p.step i/(x+p.base (i+1)) ≤ (R i:ℝ)/Q)
    {xs : List ℝ} {l : List ℕ} (h : Dom (fun i => p.term i xs) 0 l) :
    Dom (fun i => p.term i (x::xs)) 0 (row I R l) := by
  refine row_ok (g := fun i => 1/(x+p.base i)) (r := fun i => p.step i/(x+p.base (i+1)))
    inv rat (fun i => (div_pos one_pos (d i)).le) (fun i => div_nonneg (p.sp i).le (d _).le) ?_ ?_ h
  · rw [Data.term_zero,show p.a = p.base 0 by simp [Data.base]]
    ring
  · intro i
    rw [Data.term_step]
    ring

variable (h : Covers a p)
include h

theorem add_left {xs : List ℝ} {l : List ℕ} (t : Dom (fun i => p.term i xs) 0 l) :
    Dom (fun i => p.term i ((0-p.d)::xs)) 0 (row a.leftI a.left l) :=
  next (den_left p) h.leftI h.left t
theorem add_right {xs : List ℝ} {l : List ℕ} (t : Dom (fun i => p.term i xs) 0 l) :
    Dom (fun i => p.term i ((0+p.C)::xs)) 0 (row a.rightI a.right l) :=
  next (den_right p) h.rightI h.right t

theorem price (n : ℕ) : p.a*p.phi n 0 ≤ ((a.run n).P:ℝ)/Q := by
  have s := p.safe (le_refl (0:ℝ))
  have t := chain_ok (h := fun i => p.a*p.term i [0]) (r := fun i => p.step i/(0+p.base (i+1)))
    h.origin (fun i => div_nonneg (p.sp i).le (s.den _).le)
    (fun i => by rw [Data.atom_succ]; ring) (n+1) 0 Q (by
      have := p.atom_zero s
      rw [zero_add] at this
      rw [this,div_self Qr.ne'])
  have u := t.sum
  rw [chain_length] at u
  simp only [zero_add,← mul_sum] at u
  exact u

theorem error (n : ℕ) : p.eta n ≤ ((a.run n).E:ℝ)/Q := by
  have t := power_ok (h := fun k => ∏ i ∈ range k, p.step i/(0-p.d+p.base (i+1)))
    (r := fun i => p.step i/(0-p.d+p.base (i+1))) h.left
    (fun i => div_nonneg (p.sp i).le (den_left p _).le)
    (fun i => prod_range_succ _ _) (n+1) 0 Q (by simp [Qr.ne'])
  rw [zero_add] at t
  apply le_trans (le_of_eq _) t
  exact prod_congr rfl fun i _ => by rw [zero_sub,neg_add_eq_sub]

theorem slopes (n : ℕ) : p.kl n 0 ≤ ((a.run n).l:ℝ)/Q ∧ p.kr n 0 ≤ ((a.run n).r:ℝ)/Q := by
  constructor
  · exact (add_left h (add_left h (unit_ok p (n+1)))).total (by simp only [row_length,unit_length])
  · exact (add_right h (add_right h (unit_ok p (n+1)))).total (by simp only [row_length,unit_length])

theorem cubic (n : ℕ) : p.R n 0 ≤ ((a.run n).T:ℝ)/Q ∧ p.twicePair n 0 ≤ ((a.run n).W:ℝ)/Q := by
  have t := add_left h (add_right h (add_right h (unit_ok p (n+1))))
  constructor
  · exact t.total (by simp only [row_length,unit_length])
  · exact (add_left h t).total (by simp only [row_length,unit_length])

end Table

namespace Data
variable (p : Data) {w a₀ a₁ y d₀ J : ℝ}

/-! Keep the first four terms of the price at a nonnegative argument. -/
theorem head {k : ℕ} (hk : 3 ≤ k) (w0 : 0 ≤ w) (l0 : 0 ≤ a₀) (l : a₀ ≤ p.a) (u : p.a ≤ a₁)
    (y0 : 0 ≤ y) (yl : y ≤ p.j) (e : p.d ≤ d₀) :
    1/(w+a₁)*(1+a₀/(w+a₁+(p.C+d₀))*(1+(1+y)*a₀/(w+a₁+2*(p.C+d₀))*
      (1+(1+2*y)*a₀/(w+a₁+3*(p.C+d₀))))) ≤ p.phi k w := by
  have s := p.safe w0
  have a0 := p.ap
  have c0 := p.cp
  have d1 := p.dp
  have q : ∀ i : ℕ, 0 < w+p.base i := s.den
  have m : ∑ i ∈ range 4, p.term i [w] ≤ p.phi k w :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ =>
      p.nonneg i (by simp [s])
  apply le_trans _ m
  have t0 : p.term 0 [w] = 1/(w+p.a) := by
    rw [eq_div_iff (show w+p.a ≠ 0 from s.ne'),mul_comm]; exact p.atom_zero s
  have st : ∀ i : ℕ, (1+i*y)*a₀ ≤ p.step i := by
    intro i
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have : p.step i = (1+i*p.j)*p.a := by rw [step,Data.d]; ring
    rw [this]
    exact mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left yl i0) 1) l l0
      (by have := p.jp; positivity)
  have bs : ∀ i : ℕ, w+p.base i ≤ w+a₁+i*(p.C+d₀) := by
    intro i
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
    rw [Data.base,Data.B]
    linarith only [u,mul_le_mul_of_nonneg_left e i0]
  have rat : ∀ i : ℕ, (1+i*y)*a₀/(w+a₁+(i+1:ℕ)*(p.C+d₀)) ≤ p.step i/(w+p.base (i+1)) :=
    fun i => div_le_div₀ (p.sp i).le (st i) (q _) (bs _)
  have r0 := rat 0
  have r1 := rat 1
  have r2 := rat 2
  have f0 : 1/(w+a₁) ≤ 1/(w+p.a) := one_div_le_one_div_of_le s (by linarith only [u])
  have g : ∀ i : ℕ, 0 ≤ p.step i/(w+p.base (i+1)) := fun i => div_nonneg (p.sp i).le (q _).le
  have da : 0 < a₁ := a0.trans_le u
  have dd : 0 < d₀ := d1.trans_le e
  push_cast at r0 r1 r2
  simp only [zero_mul,add_zero,one_mul] at r0 r1
  have x2 := mul_le_mul r1 (add_le_add_right r2 1) (by positivity) (g 1)
  have x1 := mul_le_mul r0 (add_le_add_right x2 1) (by positivity) (g 0)
  have x0 := mul_le_mul f0 (add_le_add_right x1 1) (by positivity) (div_pos one_pos s).le
  apply x0.trans (le_of_eq _)
  simp only [sum_range_succ,range_zero,sum_empty,atom_succ,t0]
  ring

end Data

#print axioms Table.price
#print axioms Table.error
#print axioms Table.slopes
#print axioms Table.cubic
#print axioms Data.head
end Erdos1020.Slice.Traces.Peak.Nodes
