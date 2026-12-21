import Erdos1020General.MarkLinks
import Erdos1020General.MarkResponse

/-! Omission of one exterior point.  The same two inequalities give
both the pointwise and the uniform versions of the link bounds. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s t : ℕ} {M T : Row n} {i j : Fin n} {G : Family n} {H f : Row n → ℝ}
  {a b : ℝ}

def omitProb (s : ℕ) (T : Row n) := 1-((s-1:ℕ):ℝ)/T.card

def hitCost (s : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) (i : Fin n) :=
  ((s-1:ℕ):ℝ)/T.card * link (s-1) (failed M f) T i

def afterCost (s : ℕ) (M : Row n) (f : Row n → ℝ) (T : Row n) (a : ℝ) :=
  (single s M f T-a)/omitProb s T

def afterLast (s : ℕ) (j : Fin n) (f : Row n → ℝ) (T : Row n) :=
  (lastCost s j f T+omitProb s T-1)/omitProb s T

theorem omit_pos (hs : 2 ≤ s) (ht : s ≤ T.card) : 0 < omitProb s T := by
  have h : 0 < T.card := by omega
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast (show s-1 < T.card by omega)

theorem hit_nn (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ) (M T : Row n) (i : Fin n) :
    0 ≤ hitCost s M f T i :=
  mul_nonneg (by positivity) (avg_range fun X _ => failed_range rf M (insert i X)).1

theorem after_exact (hi : i ∈ T) (hs : 2 ≤ s) (ht : s ≤ T.card) (M : Row n) (f : Row n → ℝ) :
    single s M f (T.erase i) = afterCost s M f T (hitCost s M f T i) := by
  rw [afterCost,eq_div_iff (omit_pos hs ht).ne',single_mean,single_mean,
    condition hi (by omega : 1 ≤ s-1) (failed M f),hitCost,omitProb]
  ring

theorem after_le (hi : i ∈ T) (hs : 2 ≤ s) (ht : s ≤ T.card) (ha : a ≤ hitCost s M f T i) :
    single s M f (T.erase i) ≤ afterCost s M f T a := by
  rw [after_exact hi hs ht]
  exact div_le_div_of_nonneg_right (sub_le_sub_left ha _) (omit_pos hs ht).le

theorem last_after (hi : i ∈ T) (hs : 2 ≤ s) (ht : s ≤ T.card)
    (rf : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (j : Fin n) :
    afterLast s j f T ≤ lastCost s j f (T.erase i) := by
  have v : link (s-1) (worst j f) T i ≤ 1 :=
    (avg_range fun X _ => show 0 ≤ worst j f (insert i X) ∧ worst j f (insert i X) ≤ 1 from
      ⟨sub_nonneg.mpr (rf _).2,sub_le_self _ (rf _).1⟩).2
  rw [afterLast,div_le_iff₀ (omit_pos hs ht),lastCost,lastCost,
    condition hi (by omega : 1 ≤ s-1) (worst j f),omitProb]
  linarith only [mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ ((s-1:ℕ):ℝ)/T.card by positivity)]

theorem Last.single_le (l : Last M j) (dec : Decreasing f) (off : Disjoint M T) (s : ℕ) :
    single s M f T ≤ lastCost s j f T := by
  rw [single_mean]
  exact avg_mono fun _ hx => l.worst_le dec (off.mono_right (mem_powersetCard.mp hx).1)

def bills (m t : ℕ) (M T : Row n) (j : Fin n) (G : Family n) (H : Row n → ℝ)
    (a b : ℝ) (sharp : Bool) :=
  let u := afterCost (t+1) M (ind G) T a
  let v := afterCost t M H T b
  if sharp then
    sharpBill m t u v (afterLast (t+1) j (ind G) T) (afterLast t j H T)
  else coarseBill m t u v

theorem Frame.site_bills (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T)
    (ha : a ≤ hitCost (t+1) M (ind G) T i) (hb : b ≤ hitCost t M H T i) (sharp : Bool) :
    siteGain m t G H T i ≤ bills m t M T j G H a b sharp := by
  have hr := p.hr
  have ht : 2 ≤ t := by omega
  have hm := p.hm
  have r := p.room
  have q : t+1 ≤ T.card := by omega
  have z : t ≤ T.card := by omega
  have u := after_le hi (by omega) q ha
  have v := after_le hi ht z hb
  refine (p.site_sharp o l ls hi).trans ?_
  cases sharp
  · have off := p.order.disjoint.mono_right (erase_subset i T)
    refine (bill_coarse hm ht (l.single_le (decreasing_ind o.shifted) off (t+1))
      (l.single_le o.dec off t)).trans ?_
    have e : failure (m+1) t ≤ 1 := endpoint_le ((m+1)*t-1) t m
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left u (sub_nonneg.mpr e)) (price_pos (by omega) ht).le)
      (mul_le_mul_of_nonneg_left v (sub_nonneg.mpr (lower_lt (by omega) ht).le))
  exact bill_inc hm ht u v (last_after hi (by omega) q (ind_range G) j)
    (last_after hi ht z o.range j)

theorem Frame.site_uniform (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T) (sharp : Bool) :
    siteGain m t G H T i ≤ bills m t M T j G H 0 0 sharp :=
  p.site_bills o l ls hi (hit_nn (ind_range G) _ _ _ _) (hit_nn o.range _ _ _ _) sharp

theorem Frame.site_counted (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T) (sharp : Bool) :
    siteGain m t G H T i ≤ bills m t M T j G H
      (hitCost (t+1) M (ind G) T i) (hitCost t M H T i) sharp :=
  p.site_bills o l ls hi le_rfl le_rfl sharp

#print axioms after_exact
#print axioms Frame.site_uniform
#print axioms Frame.site_counted
end Erdos1020.Slice.Traces
