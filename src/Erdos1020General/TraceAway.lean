import Erdos1020General.LayerTest

/-! The disjoint selector inequality holds off both exterior layers.
We use the full positive support for the lower family. This gives
the smaller cost, which will suffice for both moment bounds. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m t : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}

def refusal (m t : ℕ) (M : Row n) (G : Family n) := exclude (m*t-1) M G

def testOff (m t : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  Score m t (K t T (refusal m t M G) X)
    (K (t-1) T (refusal m t M (Positives H)) X)

theorem Frame.off_top (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hx : X ∈ layer (t+1) T) (ok : X ∈ G) :
    lowWeight m t ≤ testOff m t M T G H X := by
  classical
  have hm := p.hm
  have ht := p.hr
  have ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have pop : (T \ X).card = m*t-1 := by
    rw [card_sdiff_of_subset sub,sz,p.pop,Nat.add_sub_cancel,Nat.succ_mul]
    omega
  have sep := p.order.disjoint
  have ux : Disjoint X (M ∪ (T \ X)) :=
    disjoint_union_right.mpr ⟨(sep.mono_right sub).symm,
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a⟩
  rw [testOff,K,K,refusal,refusal,← pop]
  apply selector (by omega) (by omega) pop p.size (sep.mono_right sdiff_subset)
    ls (completes_support o.pos_sub)
  rintro A ha subA ⟨L,inc,card,pair⟩
  apply (mem_filter.mp (o.pos_sub ha)).2.2
  rw [Nat.add_sub_cancel,← Nat.sub_add_cancel (by omega : 1 ≤ m)]
  apply Rigidity.matching_insert (F := G.filter fun B => Disjoint B A) (a := X) (mem_filter.mpr ⟨ok,ux.mono_right subA⟩)
    (card_pos.mp (by omega))
  refine ⟨L,fun B hb => ?_,card,pair⟩
  obtain ⟨good,d,out⟩ := mem_filter.mp (inc hb)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨good,d⟩,(ux.mono_right out).symm⟩

theorem Frame.off_bottom (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hy : Y ∈ layer t T) (ok : 0 < H Y) :
    lowWeight m t ≤ testOff m t M T G H Y := by
  have ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have room := p.room
  have a : (T \ Y).card = T.card-t := by rw [card_sdiff_of_subset sub,sz]
  have z : 1+t ≤ (T \ Y).card := by omega
  have e : 1+(t-1) ≤ (T \ Y).card := by omega
  have ne := powersetCard_nonempty.mpr (show 1 ≤ (T \ Y).card by omega)
  rw [testOff,K,K,← avg_disj_marginal _ 1 t z,← avg_disj_marginal _ 1 (t-1) e,
    Score,← avg_mul_left,← avg_mul_left,← avg_add]
  nth_rw 1 [← avg_const ne (lowWeight m t)]
  refine avg_mono fun I hi => ?_
  obtain ⟨si,ci⟩ := mem_powersetCard.mp hi
  obtain ⟨i,rfl⟩ := card_eq_one.mp ci
  obtain ⟨it,iy⟩ := mem_sdiff.mp (si (mem_singleton_self i))
  have g : insert i Y ∈ layer (t+1) T :=
    mem_powersetCard.mpr ⟨insert_subset it sub,by rw [card_insert_of_notMem iy,sz]⟩
  have eq : (T \ Y) \ {i} = T \ insert i Y := by ext j; simp; tauto
  rw [eq]
  exact p.off_top o ls g (o.insert ok iy)

theorem refusal_nn (m t : ℕ) (M : Row n) (G : Family n) (X : Row n) :
    0 ≤ refusal m t M G X := (response_bounds _ _ _ _).1

#print axioms Frame.off_top
#print axioms Frame.off_bottom
end Erdos1020.Slice.Traces
