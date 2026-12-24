import Erdos1020General.PeakOrdered
import Erdos1020General.PeakUpper

/-! The scale in the free variance cancels the scale of the conditional insertion variance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {S : Row n} {a : Fin n} {t : ℕ}

theorem centered_sum (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    (∑ i ∈ ground a, free m r a G H i ^ 2) ≤ ∑ i, label m r G H i ^ 2 := by
  let d := shift m r G H a / ((n:ℝ)-r)
  have f (i : Fin n) : free m r a G H i ^ 2 =
      label m r G H i ^ 2 + 2*d*free m r a G H i - d^2 := by
    change (label m r G H i+d)^2 = _ + 2*d*(label m r G H i + d) - _
    ring
  have z : ∑ i ∈ ground a, free m r a G H i = 0 := free_sum p a G H
  simp_rw [f,sum_sub_distrib,sum_add_distrib,← mul_sum,z,mul_zero,add_zero]
  apply (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem load_eq (p : Frame m r M T) (a : Fin n) :
    inflation (ground a).card (r-1) * kap (ground a).card (r-1:ℕ) =
      Ordered.Sections.R r * (1+rate n r) * kap n r := by
  have h := room p a
  have hr := p.hr
  have q := p.within
  have hp : (r:ℝ) < n := by exact_mod_cast q
  have e : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have a0 := e.trans hp
  have a1 : (0:ℝ) < n-1 := by
    have e : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have a2 := sub_pos.mpr hp
  rw [inflate_kap (by omega : 1 ≤ r-1) (by omega : r-1 < (ground a).card),
    ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,rate,Nat.cast_sub q.le,Ordered.Sections.R,kap]
  field_simp
  ring

theorem free_charge (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    charge (ground a) (r-1) (free m r a G H) ≤
      Ordered.Sections.R r * (1+rate n r) * energy m r G H := by
  have h := room p a
  have hr := p.hr
  have t : 1 ≤ r-1 := by omega
  have g : r-1 < (ground a).card := by omega
  rw [charge,lin_var t g (free_sum p a G H),energy,variance,← mul_assoc,← mul_assoc,
    ← load_eq p a]
  exact mul_le_mul_of_nonneg_left (centered_sum p a G H)
    (mul_nonneg (inflation_pos t g).le (kap_pos_nat t g).le)

theorem minus_charge (p : Frame m r M T) (o : Pair (m+1) r G H) (a : Fin n) :
    charge (ground a) (r-1) (minus m r a G H) ≤
      (1+lo r (n-r))^2*(Ordered.Sections.R r*(1+rate n r)*energy m r G H) +
      (lo r (n-r))^2*charge (ground a) (r-1) (plus m r a G H) := by
  have h := room p a
  have hr := p.hr
  have t : 1 ≤ r-1 := by omega
  have g : r-1 < (ground a).card := by omega
  let c := lo r (n-r)
  let A := layer (r-1) (ground a)
  let u := lin (free m r a G H)
  let v := lin (plus m r a G H)
  let w := lin (minus m r a G H)
  have e : dot A w w = (1+c)^2*dot A u u+c^2*dot A v v-2*c*(1+c)*dot A u v := by
    have s (Y) (hy : Y ∈ A) : w Y*w Y =
        (1+c)^2*(u Y*u Y)+c^2*(v Y*v Y)-2*c*(1+c)*(u Y*v Y) := by
      have q : w Y = (1+c)*u Y-c*v Y := linear_split p G H (mem_powersetCard.mp hy).1
      rw [q]; ring
    rw [dot,avg_congr s,avg_sub,avg_add,avg_mul_left,avg_mul_left,avg_mul_left]
    rfl
  have k : 0 ≤ c := lo_nonneg ..
  have y : 0 ≤ dot A u v := same_order p o a
  have q := e.trans_le (sub_le_self _ (by positivity))
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_left
    (free_charge p a G H) (sq_nonneg (1+c))) (c^2*charge (ground a) (r-1) (plus m r a G H)))
  unfold charge
  exact (mul_le_mul_of_nonneg_left q (inflation_pos t g).le).trans_eq (by ring)

#print axioms centered_sum
#print axioms free_charge
#print axioms minus_charge
end Erdos1020.Slice.Traces.Peak
