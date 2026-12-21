import Erdos1020General.MarkLinear

/-! The three pointwise budgets yield Gram matrices for arbitrary
lists of test functions. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m t r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {j : Fin n}
  {ι : Type*} [Fintype ι]

def labelGram (S : Row n) (w : Fin n → ℝ) (F : ι → Fin n → ℝ) (a b : ι) :=
  ∑ i ∈ S, w i * (F a i * F b i)

theorem label_gram {S : Row n} {w : Fin n → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i) (F : ι → Fin n → ℝ) :
    Positive (labelGram S w F) :=
  Positive.sum S (fun i a b => w i * (F a i * F b i))
    (fun i hi => (Positive.outer (fun a => F a i)).smul (hw i hi))

def markRest (m r : ℕ) (T : Row n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  kap n r*(pointCap m r G H-label m r G H i) -
    singleCharge m r (lastCost r i (ind G) T) (lastCost (r-1) i H T) / m

def exteriorRest (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  kap n r*(pointCap m r G H-label m r G H i) -
    (offCost m r (link r (ind G) T i) (link (r-1) H T i) +
      singleCharge m r (hitCost r M (ind G) T i) (hitCost (r-1) M H T i))

def linkRest (m t : ℕ) (M T : Row n) (j : Fin n) (G : Family n) (H : Row n → ℝ)
    (sharp : Bool) (i : Fin n) :=
  kap n (t+1:ℕ) * (bills m t M T j G H
    (hitCost (t+1) M (ind G) T i) (hitCost t M H T i) sharp - siteGain m t G H T i)

theorem Frame.mark_gram (p : Frame m r M T) (o : Pair (m+1) r G H)
    {w : Fin n → ℝ} (hw : ∀ i ∈ M, 0 ≤ w i) (F : ι → Fin n → ℝ) :
    Positive (labelGram M (fun i => w i * markRest m r T G H i) F) := by
  refine label_gram (fun i hi => mul_nonneg (hw i hi) (sub_nonneg.mpr ?_)) F
  have hm := p.hm
  rw [div_le_iff₀ (by positivity)]
  simpa only [markScale,mul_assoc,mul_comm (m:ℝ)] using p.mark_charge o hi

theorem Frame.exterior_gram (p : Frame m r M T) (o : Pair (m+1) r G H)
    (F : ι → Fin n → ℝ) :
    Positive (labelGram T (exteriorRest m r M T G H) F) :=
  label_gram (fun _ hi => sub_nonneg.mpr (p.off_charge o hi)) F

theorem Frame.link_gram (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (sharp : Bool) (F : ι → Fin n → ℝ) :
    Positive (labelGram T (linkRest m t M T j G H sharp) F) := by
  have hr := p.hr
  have kn := kap_pos_nat (by omega : 0 < t+1) (off_size p.hm (by omega) p.ground).2.1
  exact label_gram
    (fun _ hi => mul_nonneg kn.le (sub_nonneg.mpr (p.site_counted o l ls hi sharp))) F

theorem Frame.mark_moment (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (u : Fin n → ℝ) :
    ∑ i ∈ M, u i * markRest m r T G H i =
      kap n r * (pointCap m r G H * lin u M - lin (fun i => u i * label m r G H i) M) -
        singleCharge m r
          (withMark r M T (fun i X => u i*(1-ind G X)))
          (withMark (r-1) M T (fun i X => u i*(1-H X))) := by
  rw [← mark_lin,← mark_lin]
  simp only [markRest,singleCharge,lin,avg,p.size]
  have e (i : Fin n) : u i * (kap n r*(pointCap m r G H-label m r G H i) -
      (paidUpper m r * feeTop m r * lastCost r i (ind G) T +
        lowerDebit m r * feeLow m r * lastCost (r-1) i H T) / m) =
      kap n r*(pointCap m r G H*u i - u i*label m r G H i) -
      (paidUpper m r * feeTop m r * (u i*lastCost r i (ind G) T) +
        lowerDebit m r * feeLow m r * (u i*lastCost (r-1) i H T)) / m := by ring
  simp_rw [e,sum_sub_distrib,← sum_div,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum]
  ring

#print axioms Frame.mark_gram
#print axioms Frame.exterior_gram
#print axioms Frame.link_gram
#print axioms Frame.mark_moment
end Erdos1020.Slice.Traces
