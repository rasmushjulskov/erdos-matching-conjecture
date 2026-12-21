import Erdos1020General.SizeBox

/-! Connect the moment tables to the admissible coefficient and energy intervals. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains Draw Sampling
variable {C V : ℝ} {z : Region} {s : ℕ} {c : Fin n → ℝ}

structure Limits (r : ℕ) (c : Fin n → ℝ) (C V : ℝ) : Prop where
  pop : Population univ c r C (5/4*V)
  v : variance r c ≤ V

theorem size_energy (hr : 1 ≤ r) (hn : r < n) (c : Fin n → ℝ) :
    (r:ℝ)*avg univ (fun i => c i^2) = inflation n r*variance r c := by
  rw [avg,card_univ,Fintype.card_fin,variance,← mul_assoc,inflate_kap hr hn]
  ring

theorem Frame.limits (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (u : InRegion (m+1) r (coordinates (m+1) r G H) z)
    (s : 4 ≤ m → Sharpen n m r z (values (m+1) r z).cap (values (m+1) r z).variance) :
    Limits r (label m r G H) (values (m+1) r z).cap (values (m+1) r z).variance := by
  have hr := p.hr
  have hm := p.hm
  have hn := p.within
  have ne : (univ : Row n).Nonempty := card_pos.mp (by rw [card_univ,Fintype.card_fin]; omega)
  have e : avg univ (label m r G H) = 0 := by rw [avg,label_zero,zero_div]
  have w := size_energy (by omega : 1 ≤ r) hn (label m r G H)
  have a := data_range (m+1) r z
  by_cases b : 4 ≤ m
  · have t := p.sharper o u (s b)
    have h : inflation n r ≤ 5/4 := p.inflated.trans (by
      have j := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4)
        (by exact_mod_cast b : (4:ℝ) ≤ m)
      unfold xParam
      linarith only [j])
    refine ⟨⟨ne,by exact_mod_cast a.1,fun i _ => t.1 i,e,?_⟩,t.2⟩
    rw [w]
    exact mul_le_mul h t.2 (energy_nonneg (by omega) hn m G H) (by norm_num)
  obtain ⟨q,v⟩ := a.2.2 (by omega)
  rw [q,v]
  push_cast
  refine ⟨⟨ne,by norm_num,fun i _ => p.uniform_label o i,e,?_⟩,
    o.energy_cap hm (by omega) hn (Weights.third (by omega) (by omega))⟩
  rw [w]
  exact (p.uniform_energy o.toPair).trans_eq (by norm_num)

theorem Limits.global (h : Limits r c C V) (w : 0 ≤ kap n r) {d : ℕ} (hd : 2 ≤ d) :
    |powMass (kap n r) univ c d| ≤ C^(d-2)*V := by
  rw [powMass,abs_mul,abs_of_nonneg w,mul_comm (C^(d-2))]
  have e : |∑ i, c i^d| ≤ ∑ i, c i^2*C^(d-2) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => point_power (h.pop.cap i hi) hd)
  rw [← sum_mul] at e
  refine (mul_le_mul_of_nonneg_left e w).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.v (pow_nonneg h.pop.radius _)

theorem Limits.local_l1 (h : Limits r c C V) {A : ℕ → ℝ} (t : Table C (5/4*V) A)
    (hn : r ≤ n) (hs : s ≤ r) (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j) (hd : l.sum ≤ 8) :
    mean s (fun X => |monomial c l X|) ≤ A l.sum :=
  t.local_bound h.pop hs (by simpa using hs.trans hn) l hl hd

theorem Limits.local_l2 (h : Limits r c C V) {A : ℕ → ℝ} (t : Table C (5/4*V) A)
    (hn : r ≤ n) (hs : s ≤ r) (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j) (hd : l.sum ≤ 4) :
    mean s (fun X => monomial c l X^2) ≤ A (2*l.sum) :=
  t.local_square h.pop hs (by simpa using hs.trans hn) l hl hd

#print axioms Frame.limits
#print axioms Limits.global
#print axioms Limits.local_l1
#print axioms Limits.local_l2
end Erdos1020.Slice.Traces
