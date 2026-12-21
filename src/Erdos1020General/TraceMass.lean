import Erdos1020General.TraceFee

/-! Exterior gain and total marked loss at the original score. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def gain (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  blend r G H (1-lowerFail (m+1) r) (lowerFail (m+1) r)

def mass (m r : ℕ) (G : Family n) (H : Row n → ℝ) (T : Row n) :=
  avg (layer r T) (gain m r G H)

def charge (k r p : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  Score k r (loss r p M (ind G) X) (loss (r-1) p M H X)

def deficit (m r p : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  charge m r p M G H X / lowWeight m r

theorem gain_mean (ht : r ≤ T.card) (m : ℕ) (G : Family n) (H : Row n → ℝ) :
    mass m r G H T = (1-lowerFail (m+1) r)*avg (layer r T) (ind G) +
      lowerFail (m+1) r*avg (layer (r-1) T) H := by
  unfold mass gain blend nested
  rw [avg_add,avg_mul_left,avg_mul_left,avg_inc_marginal ht (Nat.sub_le r 1)]

theorem in_space (h : X ∈ layer r T) : X ∈ space r (Fin n) :=
  mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp h).2⟩

theorem Frame.gain_range (p : Frame m r M T) (o : Pair (m+1) r G H)
    (hx : X ∈ layer r T) :
    0 ≤ gain m r G H X ∧ gain m r G H X ≤ ind G X := by
  have r0 := p.hr
  have m0 := p.hm
  have a := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have h := o.lift (by omega) (in_space hx)
  unfold gain blend
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr b.le) (ind_range G X).1)
    (mul_nonneg a.le h.1),by linarith only [mul_le_mul_of_nonneg_left h.2 a.le]⟩

theorem Frame.mass_pos (p : Frame m r M T) (o : Pair (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) : 0 < mass m r G H T := by
  obtain ⟨X,hx,sub⟩ := hit
  have a : X ∈ layer r T := mem_powersetCard.mpr ⟨sub,o.uniform _ hx⟩
  have r0 := p.hr
  have m0 := p.hm
  have b := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have z := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  refine div_pos (sum_pos' (fun Y hy => (p.gain_range o hy).1) ⟨X,a,?_⟩)
    (by exact_mod_cast card_pos.mpr (show (layer r T).Nonempty from ⟨X,a⟩))
  unfold gain blend
  simp only [ind,hx,↓reduceIte,mul_one]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr b) (mul_nonneg z.le (o.lift (by omega) (in_space a)).1)

theorem Frame.balance (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    charge (m+1) r T.card M G H T = lowWeight (m+1) r*mass m r G H T := by
  have a := p.room
  have hm := p.hm
  have hr := p.hr
  have b := o.balance
  unfold Score mean space at b
  rw [charge,Score,loss_eq p.order.disjoint (by omega : r ≤ T.card),
    loss_eq p.order.disjoint (by omega : r-1 ≤ T.card),p.old.1,p.old.2,p.all,
    gain_mean (by omega : r ≤ T.card)]
  have t := weight_identity (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  linarith only [t,congrArg (· * avg (layer r T) (ind G)) t,b]

theorem Frame.mean_deficit (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (q : ℕ) :
    avg (layer r T) (deficit m r q M G H) = deficit m r q M G H T := by
  have h := p.room
  unfold deficit charge Score loss
  simp only [div_eq_mul_inv,avg_mul_right,avg_add,avg_mul_left]
  rw [hits_marginal le_rfl (by omega : r ≤ T.card),
    hits_marginal (Nat.sub_le r 1) (by omega : r ≤ T.card)]

#print axioms Frame.mass_pos
#print axioms Frame.balance
#print axioms Frame.mean_deficit
end Erdos1020.Slice.Traces
