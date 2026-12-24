import Erdos1020General.PeakWork
import Erdos1020General.MarkBudget

/-! The two conditional failures exhaust the first-coordinate budget exactly. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a : Fin n}

def failure (t : ℕ) (a : Fin n) (f : Row n → ℝ) :=
  1 - avg (layer (t-1) (ground a)) (part a f)

def lowerPrice (m r : ℕ) := lowerDebit m r * Ordered.Sections.R r

def balance (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  pointCap m r G H / inflation n r - shift m r G H a

theorem lowerPrice_pos (p : Frame m r M T) : 0 < lowerPrice m r := by
  have hr := p.hr
  have ht : (0:ℝ) < (r-1:ℕ) := by exact_mod_cast (by omega : 0 < r-1)
  exact mul_pos (debit_pos p.hm (by omega)).2.1 (by unfold Ordered.Sections.R; positivity)

theorem north (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (a : Fin n) : Parents (r-1) (ground a) (part a (slack m r G H)) (part a H) := by
  have hr := p.hr
  refine ⟨fun Y _ => o.range (insert a Y),?_⟩
  intro Y hy d j hj
  obtain ⟨x,y⟩ := mem_sdiff.mp hj
  have v := o.insert d (i := j) (show j ∉ insert a Y by
    rw [mem_insert]
    exact not_or.mpr ⟨(mem_erase.mp x).1,y⟩)
  rw [part,insert_comm]
  exact (o.localizes p.hm (by omega) p.ground ls _ v).1

theorem failure_nn (a : Fin n) {f : Row n → ℝ} (t : ℕ) (_ht : 1 ≤ t) (h : t ≤ n)
    (w : ∀ X, f X ≤ 1) : 0 ≤ failure t a f := by
  have ne : (layer (t-1) (ground a)).Nonempty :=
    powersetCard_nonempty.mpr (by simp [ground]; omega)
  rw [failure,sub_nonneg]
  exact (avg_mono (A := layer (t-1) (ground a)) fun X _ => w (insert a X)).trans_eq (avg_const ne _)

theorem failure_site (a : Fin n) (t : ℕ) (ht : 1 ≤ t) (h : t ≤ n) (f : Row n → ℝ) :
    missSite t f a = ((t:ℝ)/n)*failure t a f := by
  have ne : (layer (t-1) (ground a)).Nonempty :=
    powersetCard_nonempty.mpr (by simp [ground]; omega)
  rw [missSite,site,ip,space,dot,site_avg (mem_univ _) ht,card_univ,Fintype.card_fin,
    Traces.link,avg_sub,avg_const ne]
  rfl

theorem ledger (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ) :
    balance m r a G H = upperDebit m r * failure r a (ind G) +
      lowerPrice m r * failure (r-1) a H := by
  have hr := p.hr
  have h := p.within
  have q := p.point_budget G H a
  rw [failure_site a _ (by omega) (by omega),failure_site a _ (by omega) (by omega)] at q
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c := inflate_kap (by omega : 1 ≤ r) h
  have z := inflation_pos (by omega : 1 ≤ r) h
  rw [balance,shift,lowerPrice,Ordered.Sections.R]
  rw [← sub_div,div_eq_iff z.ne']
  apply mul_left_cancel₀ (kap_pos_nat (by omega : 1 ≤ r) h).ne'
  rw [q]
  have e : ((r-1:ℕ):ℝ)/r * ((r:ℝ)/n) = (r-1:ℕ)/ (n:ℝ) := by field_simp
  rw [mul_left_comm (kap _ _),mul_comm (kap _ _),c,← e]
  ring

#print axioms north
#print axioms failure_site
#print axioms ledger
end Erdos1020.Slice.Traces.Peak
