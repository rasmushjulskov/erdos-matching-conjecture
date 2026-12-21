import Erdos1020General.MarkRange

/-! The two means and the positions of the separating coefficients.
Both the last mark and the first exterior point can be used as a cut. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i j : Fin n}
  {c : Fin n → ℝ} {z C : ℝ}

def ratio (m r : ℕ) := (1/(r:ℝ))/((1+xParam m)*(1-1/(r:ℝ)))

def Separates (M T : Row n) (c : Fin n → ℝ) (z : ℝ) :=
  (∀ i ∈ M, z ≤ c i) ∧ (∀ j ∈ T, c j ≤ z)

structure First (T : Row n) (i : Fin n) : Prop where
  mem : i ∈ T
  below : ∀ j ∈ T, i ≤ j

theorem Frame.nonempty (p : Frame m r M T) : M.Nonempty ∧ T.Nonempty := by
  have a := p.hm
  have b := p.hr
  have h := p.room
  exact ⟨card_pos.mp (by rw [p.size]; omega),card_pos.mp (by omega)⟩

theorem Frame.first (p : Frame m r M T) : ∃ i, First T i :=
  ⟨T.min' p.nonempty.2,min'_mem T _,fun _ hj => min'_le T _ hj⟩

theorem Frame.last (p : Frame m r M T) : ∃ i, Last M i :=
  has_last (card_pos.mpr p.nonempty.1)

theorem Frame.ordered (p : Frame m r M T) (o : Pair (m+1) r G H) :
    Antitone (label m r G H) := by
  have h := p.hr
  have a := p.hm
  have b : 2 ≤ r := by omega
  exact o.ordered b (off_size a b p.ground).2.1 (up_nonneg a b) (low_pos a b).le
    (low_pos (by omega) b).le

theorem Frame.at_last (p : Frame m r M T) (hc : Antitone c) (l : Last M i) :
    Separates M T c (c i) :=
  ⟨fun _ h => hc (l.top _ h),fun _ h => hc (p.order _ l.mem _ h).le⟩

theorem Frame.at_first (p : Frame m r M T) (hc : Antitone c) (b : First T i) :
    Separates M T c (c i) :=
  ⟨fun _ h => hc (p.order _ h _ b.mem).le,fun _ h => hc (b.below _ h)⟩

theorem Frame.ratio_eq (p : Frame m r M T) : ratio m r = (m:ℝ)/T.card := by
  have hr := p.hr
  have hm := p.hm
  have z : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [ratio,xParam,p.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ r by omega),
    Nat.cast_one,show 1-1/(r:ℝ) = ((r:ℝ)-1)/r by field_simp]
  field_simp

theorem Frame.ratio_bounds (p : Frame m r M T) : 0 < ratio m r ∧ ratio m r ≤ 1 := by
  have hm := p.hm
  have ht := card_pos.mpr p.nonempty.2
  have v : m ≤ T.card := by
    have r0 := p.hr
    rw [p.pop]
    simpa using Nat.mul_le_mul (Nat.le_succ m) (show 1 ≤ r-1 by omega)
  rw [p.ratio_eq]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast v)⟩

theorem Frame.mean_balance (p : Frame m r M T) (hc : ∑ i, c i = 0) :
    avg T c = -ratio m r * avg M c := by
  have h : ∑ i ∈ T, c i = -∑ i ∈ M, c i := by
    rw [eq_neg_iff_add_eq_zero,add_comm,← sum_union p.order.disjoint,p.all,hc]
  rw [p.ratio_eq,avg,h,K5M2.sum_eq_card_mul_avg,p.size]
  ring

theorem Frame.cut_bounds (p : Frame m r M T) (hc : ∑ i, c i = 0) (sep : Separates M T c z)
    (cap : ∀ i ∈ M, c i ≤ C) :
    0 ≤ avg M c ∧ -ratio m r*C ≤ -ratio m r*avg M c ∧
      -ratio m r*avg M c ≤ z ∧ z ≤ avg M c ∧ avg M c ≤ C := by
  have a : avg M c ≤ C :=
    (avg_mono (g := fun _ => C) cap).trans_eq (avg_const p.nonempty.1 C)
  have b : z ≤ avg M c :=
    (avg_const p.nonempty.1 z).symm.trans_le (avg_mono sep.1)
  have d : -ratio m r*avg M c ≤ z := by
    rw [← p.mean_balance hc]
    exact (avg_mono (g := fun _ => z) sep.2).trans_eq (avg_const p.nonempty.2 z)
  have q := p.ratio_bounds.1
  refine ⟨?_,mul_le_mul_of_nonpos_left a (neg_nonpos.mpr q.le),d,b,a⟩
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+ratio m r by positivity)
  linarith only [b,d]

theorem Frame.cut_links (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (b : First T j) {v : ℝ} (hi : excess r G H ≤ v) :
    OrderedMoments T (label m r G H) (link r (ind G) T)
      (-negCap n m r v) (label m r G H j) ∧
    OrderedMoments T (label m r G H) (markedLink r M (ind G) T)
      (-negCap n m r v) (label m r G H j) := by
  have h := p.room
  have hr := p.hr
  exact link_moments (decreasing_ind o.shifted) (p.ordered o.toPair) p.order.disjoint
    (by omega) (by omega) (fun i _ => (p.region_caps o le_rfl hi i).1)
    (p.at_first (p.ordered o.toPair) b).2

theorem Frame.lower_cut_links (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (b : First T j) {v : ℝ} (hi : excess r G H ≤ v) :
    OrderedMoments T (label m r G H) (link (r-1) H T)
      (-negCap n m r v) (label m r G H j) ∧
    OrderedMoments T (label m r G H) (markedLink (r-1) M H T)
      (-negCap n m r v) (label m r G H j) := by
  have h := p.room
  have hr := p.hr
  exact link_moments o.dec (p.ordered o.toPair) p.order.disjoint
    (by omega) (by omega) (fun i _ => (p.region_caps o le_rfl hi i).1)
    (p.at_first (p.ordered o.toPair) b).2

#print axioms Frame.ratio_bounds
#print axioms Frame.mean_balance
#print axioms Frame.cut_bounds
#print axioms Frame.cut_links
#print axioms Frame.lower_cut_links
end Erdos1020.Slice.Traces
