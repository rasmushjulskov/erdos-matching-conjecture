import Erdos1020General.MomentKeys

/-! All symbol bounds use the same assignment, with ordinary multiplication on products. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {z : Region} {u : Setup n m r} {w : Row n → Row n → ℝ} {a : ℝ}

theorem Sample.bound (su : Meets u z) (s : Sample) (valid : s.valid)
    (tag : Tag) (hw : Bounded r w a) (ha : 0 ≤ a) :
    |s.mean u w tag| ≤ a * (s.cost (values (m+1) r z):ℝ) := by
  cases s with
  | raw l =>
    exact hw.local_estimate ha tag su.limits (certified _ _ _) su.frame.within.le l valid.1 valid.2
  | field b l =>
    have e := root_bound (m+1) r z l.sum valid.2
    rw [cost]
    push_cast
    exact hw.priced_estimate ha tag su.frame su.line su.limits (certified _ _ _) l valid.1 valid.2
      b e.1 e.2
  | square b c =>
    rw [cost]
    push_cast
    exact hw.paired_estimate ha su.frame su.line b c

theorem unit_abs {x : ℝ} (h : 0 ≤ x ∧ x ≤ 1) : |x| ≤ ((1:ℚ):ℝ) := by
  rw [abs_of_nonneg h.1,Rat.cast_one]
  exact h.2

theorem Key.bound (su : Meets u z) (k : Key) (valid : k.valid) :
    |k.value u| ≤ (k.cost (values (m+1) r z):ℝ) := by
  have p := su.frame
  have o := su.line.toPair
  have l := su.limits
  have hr := p.hr
  cases k with
  | e => exact unit_abs (p.excess_range o)
  | v =>
    have nn := energy_nonneg (by omega : 1 ≤ r) p.within m u.G u.H
    exact (abs_of_nonneg nn).le.trans l.v
  | h1 => exact (p.lower_projection o).trans (by change (1:ℝ)/4 ≤ ((1:ℚ):ℝ); norm_num)
  | anchor => simpa only [value,cost,Rat.cast_one] using p.anchor_le o
  | sep | z => exact l.pop.cap _ (mem_univ _)
  | z0 => exact unit_abs (avg_range fun X _ => ind_range u.G X)
  | z1 => exact unit_abs (avg_range fun Y _ => o.range Y)
  | t0 => exact unit_abs (single_range (ind_range _) _ _ _)
  | t1 => exact unit_abs (single_range o.range _ _ _)
  | p0 => exact unit_abs (last_range (ind_range _) _ _ _)
  | p1 => exact unit_abs (last_range o.range _ _ _)
  | rmean => exact unit_abs su.range
  | top j =>
    rw [cost,Rat.cast_pow]
    exact p.mark_abs l j
  | power j =>
    rw [cost,Rat.cast_mul,Rat.cast_pow]
    exact l.global p.kap_pos.le valid
  | moment tag s =>
    simpa only [value,cost,one_mul] using
      s.bound su valid tag (tag.bounded p o) zero_le_one
  | bin tag d j s =>
    have a := (data_range (m+1) r z).1
    rw [cost]
    push_cast
    exact s.bound su valid.2 tag (tag.bin_bound p o l valid.1 j) (by positivity)
  | first i j =>
    rw [cost,Rat.cast_mul]
    exact (pair_root p o l i j).1
  | move i j =>
    rw [cost,Rat.cast_mul]
    exact (pair_root p o l i j).2

abbrev Column := List Key

def eval (u : Setup n m r) (col : Column) := (col.map (Key.value u)).prod
def amount (q : Draw.Data) (col : Column) := (col.map (Key.cost q)).prod
def rounded (q : Draw.Data) (col : Column) : ℕ := ⌈amount q col⌉₊

theorem amount_bound (su : Meets u z) (col : Column) (valid : ∀ k ∈ col, Key.valid k) :
    |eval u col| ≤ (amount (values (m+1) r z) col:ℝ) := by
  induction col with
  | nil => simp [eval,amount]
  | cons k ks ih =>
    have a := k.bound su (valid k (List.mem_cons_self ..))
    have b := ih (fun i hi => valid i (List.mem_cons_of_mem k hi))
    simp only [eval,amount,List.map_cons,List.prod_cons,abs_mul,Rat.cast_mul]
    exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)

theorem column_bound (su : Meets u z) (col : Column) (valid : ∀ k ∈ col, Key.valid k) :
    |eval u col| ≤ (rounded (values (m+1) r z) col:ℝ) := by
  refine (amount_bound su col valid).trans ?_
  unfold rounded
  exact_mod_cast Nat.le_ceil (amount (values (m+1) r z) col)

#print axioms Sample.bound
#print axioms Key.bound
#print axioms amount_bound
#print axioms column_bound
end Erdos1020.Slice.Traces.Moments
