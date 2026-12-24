import Erdos1020General.OuterSpend

/-! Fill the chosen exterior places with a uniform subset of the input.
After disjoint averaging the result is the actual complementary test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {s j q : ℕ} {i : Fin n}

def draw (s q : ℕ) (M : Row n) (f : Row n → ℝ) (X : Row n) :=
  1-avoid s M.card q+avoid s M.card q*avg (layer s X) f-loss s q M f X

def field (m r q : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  price m r * draw r q M (ind G) X + draw (r-1) q M H X

def off (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  field m r (T.card-r) M G H

def atMark (m r : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (i : Fin n) :=
  field m r (T.card-r+1) (M.erase i) G H

def slack (m r : ℕ) (T : Row n) (f : Row n → ℝ) (X : Row n) :=
  (price m r-K r T f X)/xParam m

theorem draw_mean (hs : s ≤ r) (ht : r ≤ T.card) (q : ℕ) (M : Row n) (f : Row n → ℝ) :
    avg (layer r T) (draw s q M f) = draw s q M f T := by
  unfold draw loss
  rw [avg_sub,avg_add,avg_const (powersetCard_nonempty.mpr ht),avg_mul_left,
    avg_inc_marginal ht hs,hits_marginal hs ht]

theorem field_mean (ht : r ≤ T.card) (m q : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) :
    avg (layer r T) (field m r q M G H) = field m r q M G H T := by
  unfold field
  rw [avg_add,avg_mul_left,draw_mean le_rfl ht,draw_mean (Nat.sub_le r 1) ht]

theorem field_draw (hd : Disjoint M T) (hx : X ∈ layer j T)
    (room : r+j ≤ T.card) (hs : s ≤ r) (f : Row n → ℝ) :
    K r T (draw s (T.card-j) M f) X = K s (M ∪ T) f X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have size : (T \ X).card = T.card-j := by rw [card_sdiff_of_subset sub,sz]
  have e : (M ∪ T) \ X = M ∪ (T \ X) := by
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (hd.mono_right sub)]
  unfold K
  rw [e,draw_mean hs (by omega),draw,← size,
    loss_eq (hd.mono_right (show T \ X ⊆ T from sdiff_subset)) (by omega)]
  ring

theorem field_K (hd : Disjoint M T) (hx : X ∈ layer j T) (room : r+j ≤ T.card) (m : ℕ)
    (G : Family n) (H : Row n → ℝ) :
    K r T (field m r (T.card-j) M G H) X =
      price m r*K r (M ∪ T) (ind G) X+K (r-1) (M ∪ T) H X := by
  unfold field
  rw [K,avg_add,avg_mul_left]
  exact congrArg₂ (· + ·) (congrArg (price m r * ·) (field_draw hd hx room le_rfl (ind G)))
    (field_draw hd hx room (Nat.sub_le r 1) H)

theorem tested (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (hx : X ∈ G) :
    price m r*K r univ (ind G) X+K (r-1) univ H X ≤ price m r := by
  have hr := p.hr
  have hm := p.hm
  have b : 2 ≤ r := by omega
  have sc := (o.off_upper hm b p.ground ls hx).1
  have size : r ≤ Xᶜ.card := by
    rw [card_compl,Fintype.card_fin,o.uniform _ hx]
    have room := (off_size hm b p.ground).2.2
    omega
  rw [K_test size,Score] at sc
  rw [price,div_mul_eq_mul_div,div_add' _ _ _ (low_pos hm b).ne',
    div_le_div_iff_of_pos_right (low_pos hm b)]
  linarith only [sc]

theorem off_pos (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (hx : X ∈ layer r T) (yes : X ∈ G) : 0 ≤ slack m r T (off m r M T G H) X := by
  have a := p.room
  rw [slack,off,field_K p.order.disjoint hx (by omega),p.all]
  exact div_nonneg (sub_nonneg.mpr (tested p o ls yes)) (x_pos p.hm).le

theorem mark_pos (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (hi : i ∈ M) (hx : X ∈ layer (r-1) T) (yes : insert i X ∈ G) :
    0 ≤ slack m r T (atMark m r M T G H i) X := by
  have hr := p.hr
  have a := p.room
  have hd := p.order.disjoint.mono_left (erase_subset i M)
  have e : (M.erase i ∪ T) \ X = (univ : Row n) \ insert i X := by
    rw [← p.all]
    ext j
    simp only [mem_sdiff,mem_union,mem_erase,mem_insert]
    have u : i ∉ T := disjoint_left.mp p.order.disjoint hi
    by_cases h : j = i
    · simp [h,u]
    simp [h]
  rw [slack,atMark,show T.card-r+1 = T.card-(r-1) by omega,field_K hd hx (by omega)]
  have l := tested p o ls yes
  apply div_nonneg _ (x_pos p.hm).le
  apply sub_nonneg.mpr
  rw [K,K,e]
  exact l

#print axioms draw_mean
#print axioms field_draw
#print axioms field_K
#print axioms tested
#print axioms off_pos
#print axioms mark_pos
end Erdos1020.Slice.Traces.Outer
