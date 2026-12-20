import Erdos1020General.ChordDensity

/-! Any lower row may be inserted into the upper family, so the density
of the lower family is bounded by the density of every upper link. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {q d n r : ℕ} {G H : Family n}

def density (r : ℕ) (G : Family n) := (G.card : ℝ) / n.choose r

def LinkBound (q d : ℕ) : Prop :=
  ∀ (G H : Family (q+1)), (∀ X ∈ G, X.card = d+1) → (∀ Y ∈ H, Y.card = d) →
    Twin.Completes G H → density d H ≤ density d (Twin.part G true)

theorem density_mean (u : ∀ X ∈ G, X.card = r) :
    density r G = avg (space r (Fin n)) (ind G) := by
  simpa [K, density, space] using (K_count u ∅).symm

theorem completes_superset (h : Twin.Completes G H) {X Y : Row n}
    (hy : Y ∈ H) (sub : Y ⊆ X) (num : X.card = Y.card+1) : X ∈ G := by
  have ne : ¬ X ⊆ Y := fun v => by have := card_le_card v; omega
  obtain ⟨i,hi,off⟩ := not_subset.mp ne
  have eq := eq_of_subset_of_card_le (insert_subset hi sub)
    (by rw [card_insert_of_notMem off,num])
  exact eq ▸ h _ hy i off

theorem density_shadow (hr : 1 ≤ r) (hn : r ≤ n)
    (u : ∀ X ∈ G, X.card = r) (v : ∀ Y ∈ H, Y.card = r-1) (h : Twin.Completes G H) :
    density (r-1) H ≤ density r G := by
  have e : r ≤ (univ : Finset (Fin n)).card := by simpa
  rw [density_mean u, density_mean v, space, ← avg_inc_marginal e (Nat.sub_le r 1)]
  refine avg_mono fun X hx => ?_
  have size := (mem_powersetCard.mp hx).2
  have ne : (layer (r-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
  rw [← avg_const ne (ind G X)]
  refine avg_mono fun Y hy => ?_
  by_cases hh : Y ∈ H
  · have g := completes_superset h hh (mem_powersetCard.mp hy).1
      (by rw [size,v _ hh,Nat.sub_add_cancel hr])
    simp [ind,hh,g]
  simp [ind,hh]
  split <;> norm_num

theorem completes_sections {G H : Family (q+1)} (ins : Twin.Completes G H) :
    Twin.part H false ⊆ Twin.part G true ∧
    Twin.Completes (Twin.part G true) (Twin.part H true) := by
  constructor
  · intro Y hy
    exact Twin.mem_part.mpr (ins _ (Twin.mem_part.mp hy) (Fin.last q) (by simp [Twin.liftEdge]))
  intro Y hy i off
  have h := ins _ (Twin.mem_part.mp hy) i.castSucc (by rwa [Twin.old])
  rw [Twin.mem_part]
  simp only [Twin.liftEdge, ↓reduceIte, map_insert, insert_comm (Fin.last q)] at h ⊢
  exact h

theorem link_bound (hd : 1 ≤ d) (hq : d ≤ q) : LinkBound q d := by
  intro G H ug uh ins
  obtain ⟨inc,com⟩ := completes_sections ins
  have g := Twin.link_uniform ug
  have h : ∀ Y ∈ Twin.part H true, Y.card = d-1 :=
    Twin.link_uniform (by rwa [Nat.sub_add_cancel hd])
  have sh := density_shadow hd hq g h com
  have c := card_le_card inc
  have v : ((Twin.part H false).card : ℝ) ≤ (Twin.part G true).card := by exact_mod_cast c
  have p : (0 : ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos hq
  have t : (0 : ℝ) < q.choose (d-1) := by exact_mod_cast Nat.choose_pos (show d-1 ≤ q by omega)
  have size : (q+1).choose d = q.choose (d-1) + q.choose d := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd] using Nat.choose_succ_succ q (d-1)
  unfold density at sh ⊢
  rw [Twin.split_card H,size,Nat.cast_add,Nat.cast_add]
  rw [div_le_div_iff₀ t p] at sh
  rw [div_le_div_iff₀ (add_pos t p) p]
  linarith only [mul_le_mul_of_nonneg_right v p.le,sh]

theorem density_split {G : Family (q+1)} (hd : 1 ≤ d) (hq : d ≤ q) :
    density d G = (1 - (d:ℝ)/(q+1)) * density d (Twin.part G false) +
      (d:ℝ)/(q+1) * density (d-1) (Twin.part G true) := by
  have p : (0 : ℝ) < q.choose d := by exact_mod_cast Nat.choose_pos hq
  have t : (0 : ℝ) < q.choose (d-1) := by exact_mod_cast Nat.choose_pos (show d-1 ≤ q by omega)
  have y : (0 : ℝ) < (q+1).choose d := by exact_mod_cast Nat.choose_pos (show d ≤ q+1 by omega)
  have sum : ((q+1).choose d : ℝ) = q.choose (d-1) + (q.choose d : ℝ) := by
    exact_mod_cast (show (q+1).choose d = q.choose (d-1) + q.choose d by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd] using Nat.choose_succ_succ q (d-1))
  have link : (q+1:ℝ) * (q.choose (d-1) : ℝ) = (d:ℝ) * (q+1).choose d := by
    exact_mod_cast (show (q+1)*q.choose (d-1) = d * (q+1).choose d by
      rw [Nat.mul_comm d]
      simpa only [Nat.sub_add_cancel hd] using Nat.add_one_mul_choose_eq q (d-1))
  have e : (d:ℝ)/(q+1) = q.choose (d-1) / ((q+1).choose d : ℝ) :=
    (div_eq_div_iff (by positivity) y.ne').mpr (by linarith only [link])
  have e' : 1 - (d:ℝ)/(q+1) = q.choose d / ((q+1).choose d : ℝ) := by
    rw [e,one_sub_div y.ne',sum,add_sub_cancel_left]
  rw [e',e]
  unfold density
  rw [Twin.split_card G,Nat.cast_add]
  field_simp

#print axioms density_shadow
#print axioms link_bound
#print axioms density_split
end Erdos1020.Slice
