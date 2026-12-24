import Erdos1020General.LinkPriceProject
import Erdos1020General.SectionChain
import Erdos1020General.SectionCenters

/-! The last label is extremal. The nested upper test pays a variance
deficit on the through section when the two lower densities differ. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}

def lost (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  -Peak.shift m r G H a

theorem lost_nonneg (p : Frame m r M T) (o : Pair (m+1) r G H) (ha : Final a) :
    0 ≤ lost m r a G H := by
  have hm := p.hm
  have hr := p.hr
  have l : Antitone (label m r G H) := o.ordered (by omega) p.within
    (up_nonneg hm (by omega)) (low_pos hm (by omega)).le (low_pos (by omega) (by omega)).le
  have b : ∑ _i : Fin n, label m r G H a ≤ ∑ i, label m r G H i := by
    refine sum_le_sum fun i _ => l ?_
    rcases eq_or_ne i a with e|e
    · exact e.le
    exact (ha i e).le
  rw [label_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have h : (0:ℝ) < n := by
    have := p.within
    exact_mod_cast (show 0 < n by omega)
  exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
    (nonpos_of_mul_nonpos_right b h) (inflation_pos (by omega) p.within).le)

theorem sandwich {w A L h g T : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ A) (he : A ≤ 1-w)
    (l : 0 ≤ L) (lh : L ≤ h) (hg : h ≤ g) (g1 : g ≤ 1)
    (e : T = (1-w)*h+w*L+A*(g-h)) :
    (1-w)*h+w*L ≤ T ∧ (1-w)*w*(h-L) ≤ T*(1-T) := by
  have h1 := hg.trans g1
  have w1 := ha.trans he
  have t := mul_nonneg ha (sub_nonneg.mpr hg)
  have f : (1-w)*h+w*L ≤ T := by rw [e]; exact le_add_of_nonneg_right t
  have lt : (1-w)*h ≤ T := le_trans (le_add_of_nonneg_right (mul_nonneg hw l)) f
  have ht : w*(1-L) ≤ 1-T := by
    have d := mul_le_mul he (sub_le_sub g1 (le_refl h)) (sub_nonneg.mpr hg) w1
    linarith only [e,d]
  have z := mul_nonneg hw (sub_nonneg.mpr (lh.trans h1))
  have b := mul_le_mul lt ht z (le_trans (mul_nonneg w1 (l.trans lh)) lt)
  have d := mul_nonneg (mul_nonneg w1 hw) (mul_nonneg l (sub_nonneg.mpr h1))
  exact ⟨f,by linarith only [b,d]⟩

theorem through_bounds (p : Frame m r M T) (o : Pair (m+1) r G H) (ha : Final a) :
    let w := lowWeight m r * Sections.R r
    let D := layer (r-1) (ground a)
    let f := part a (upperTest m r G H)
    (1-w)*offMean r a H+w*lastMean r a H ≤ avg D f ∧
    (1-w)*w*Sections.factor m r*(mean (r-1) H-lastMean r a H) ≤
      avg D (fun X => f X * (1-f X)) := by
  intro w D f
  have hm := p.hm
  have hr := p.hr
  have b := low_pos hm (by omega : 2 ≤ r)
  have rp : 0 ≤ Sections.R r := by unfold Sections.R; positivity
  have bb : upWeight m r ≤ 1-w :=
    sub_le_sub le_rfl (mul_le_of_le_one_right b.le (div_le_one_of_le₀
      (by exact_mod_cast Nat.sub_le r 1) (Nat.cast_nonneg _)))
  have h (X) (hx : X ∈ D) := sandwich (mul_nonneg b.le rp) (up_nonneg hm (by omega))
    bb (lifted ha (by omega) o hx).1 (lifted ha (by omega) o hx).2 (chain o hx)
    (ind_range G (insert a X)).2 (part_test m (by omega) G H hx)
  have v := avg_mono fun X hx => (h X hx).1
  have u := avg_mono fun X hx => (h X hx).2
  unfold D at v u
  rw [avg_add,avg_mul_left,avg_mul_left,mean_lift a p.room_all] at v
  rw [avg_mul_left,avg_sub,mean_lift a p.room_all] at u
  have q : avg (layer (r-1) (ground a)) H - lastMean r a H =
      Sections.factor m r*(mean (r-1) H-lastMean r a H) := by
    rw [mul_sub,split_avg a hm (by omega) p.ground,Sections.factor,offMean]
    ring
  rw [q,← mul_assoc] at u
  exact ⟨v,u⟩

#print axioms lost_nonneg
#print axioms through_bounds
end Erdos1020.Slice.LinkPrice
