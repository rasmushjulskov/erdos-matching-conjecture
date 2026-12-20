import Erdos1020General.TwinChord
import Erdos1020General.K3Shift

/-!
# Where the three-member chord still needs a proof

A single lower-layer set forces at least half the middle layer of its
complement to be missing. At rank two this and shadow interpolation
suffice. At higher ranks the same calculation removes both ends of the
range of upper-layer sizes. This module is independent of the EMC proof.
-/

namespace Erdos1020
open Finset Twin

namespace Twin
variable {q r : ℕ} {G H : Family q}

/-- Given a guard at Y, pair up the r-sets on its complement. At most
one member of each complementary pair can occur in G. -/
theorem guard_half (hr : 1 ≤ r) {Y : Finset (Fin q)} (size : Yᶜ.card = 2*r)
    (guard : ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) :
    2 * (Yᶜ.powersetCard r ∩ G).card ≤ (2*r).choose r := by
  let L := Yᶜ.powersetCard r
  have count : (L ∩ G).card ≤ (L \ G).card := by
    apply card_le_card_of_injOn (fun X => Yᶜ \ X)
    · intro X hX
      obtain ⟨hl, hg⟩ := mem_inter.mp hX
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hl
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset, ?_⟩, ?_⟩
      · rw [card_sdiff_of_subset sub, size, sz]
        omega
      intro h
      have d : Disjoint X (Yᶜ \ X) := disjoint_left.mpr fun _ m p => (mem_sdiff.mp p).2 m
      have ne := d.ne (show X ≠ ⊥ from (card_pos.mp (sz.symm ▸ hr : 0 < X.card)).ne_empty)
      exact guard (outside_pair hg h ne d (subset_compl_iff_disjoint_right.mp sub)
        (subset_compl_iff_disjoint_right.mp sdiff_subset))
    · intro X hX Z hZ eq
      exact (Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_inter.mp hX).1).1).symm.trans
        ((congrArg (fun A => Yᶜ \ A) eq).trans
          (Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (mem_inter.mp hZ).1).1))
  have split := card_sdiff_add_card_inter L G
  have sz : L.card = (2*r).choose r := by simp only [L, card_powersetCard, size]
  change 2 * (L ∩ G).card ≤ _
  omega

theorem guard_missing (hr : 1 ≤ r) (pop : q = 3*r-1)
    (ug : ∀ X ∈ G, X.card = r) (uh : ∀ Y ∈ H, Y.card = r-1)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (active : H.Nonempty) :
    2 * G.card + (2*r).choose r ≤ 2 * q.choose r := by
  obtain ⟨Y, hY⟩ := active
  have size : Yᶜ.card = 2*r := by rw [card_compl, Fintype.card_fin, uh _ hY]; omega
  have half := guard_half hr size (guard _ hY)
  have union : Yᶜ.powersetCard r ∪ G ⊆ layer q r :=
    union_subset (fun _ m => in_layer.mpr (mem_powersetCard.mp m).2)
      (fun X m => in_layer.mpr (ug X m))
  have cap := card_le_card union
  rw [layer_size] at cap
  have eq := card_union_add_card_inter (Yᶜ.powersetCard r) G
  rw [card_powersetCard, size] at eq
  omega

/-- Count ordered disjoint pairs by either coordinate. -/
private lemma swap_count (A B : Family q) :
    (∑ X ∈ A, (B.filter fun Y => Disjoint X Y).card) =
      ∑ Y ∈ B, (A.filter fun X => Disjoint Y X).card := by
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun X _ => sum_congr rfl fun Y _ => by simp [disjoint_comm]

/-- At most half a layer can be intersecting when two members fit.
Each member has the same positive number of disjoint neighbors. -/
private lemma half_intersecting {S : Finset (Fin q)} (space : 2*r ≤ S.card)
    (sub : H ⊆ S.powersetCard r)
    (inter : ∀ Y ∈ H, ∀ Z ∈ H, ¬Disjoint Y Z) :
    2 * H.card ≤ S.card.choose r := by
  let L := S.powersetCard r
  let d := (S.card-r).choose r
  have deg (X) (m : X ∈ L) : (L.filter fun Y => Disjoint X Y).card = d := by
    obtain ⟨inc, sz⟩ := mem_powersetCard.mp m
    have e : L.filter (Disjoint X) = (S \ X).powersetCard r := by
      ext Y
      simp only [L, mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm (a := Y)]
      tauto
    rw [e, card_powersetCard, card_sdiff_of_subset inc, sz]
  have low (X) (m : X ∈ H) : ((L \ H).filter fun Y => Disjoint X Y).card = d := by
    rw [← deg X (sub m)]
    congr 1
    ext Y
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,fun v => inter _ m _ v h.2⟩,h.2⟩⟩
  have bound : H.card*d ≤ (L \ H).card*d := by
    rw [← sum_const_nat low, swap_count]
    calc
      _ ≤ ∑ _X ∈ L \ H, d := sum_le_sum fun X m =>
        (card_le_card (filter_subset_filter _ sub)).trans_eq (deg X (mem_sdiff.mp m).1)
      _ = _ := by simp
  have le := Nat.le_of_mul_le_mul_right bound (Nat.choose_pos (by omega))
  have split := card_sdiff_add_card_eq_card sub
  change (L \ H).card + H.card = _ at split
  rw [card_powersetCard] at split
  omega

/-- If all disjoint lower pairs outside a missing row are confined to
rows in E, then 2|H| ≤ |missing| + |E|. The guard alone suffices.
In particular E may be empty when H is intersecting. -/
theorem guard_incidence (hr : 2 ≤ r) (pop : q = 3*r-1)
    (ug : ∀ X ∈ G, X.card = r) (uh : ∀ Y ∈ H, Y.card = r-1)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (E : Family q) (cover : ∀ X ∈ layer q r \ G, X ∉ E →
      ∀ Y ∈ H, ∀ Z ∈ H, Disjoint X Y → Disjoint X Z → ¬ Disjoint Y Z) :
    G.card + 2 * H.card ≤ q.choose r + E.card := by
  let D := layer q r \ G
  let m := (2*r-1).choose (r-1)
  have low (Y) (hy : Y ∈ H) : m ≤ (D.filter fun X => Disjoint Y X).card := by
    have sz : Yᶜ.card = 2*r := by rw [card_compl,Fintype.card_fin,uh _ hy]; omega
    have half := guard_half (by omega) sz (guard Y hy)
    have split := card_sdiff_add_card_inter (Yᶜ.powersetCard r) G
    rw [card_powersetCard, sz] at split
    have eq : (2*r).choose r = m+m := by
      have step := Nat.choose_succ_succ (2*r-1) (r-1)
      rw [show (2*r-1).succ = 2*r by omega, show (r-1).succ = r by omega,
        ← Nat.choose_symm (show r ≤ 2*r-1 by omega), show 2*r-1-r = r-1 by omega] at step
      exact step
    refine le_trans (show m ≤ (Yᶜ.powersetCard r \ G).card by omega) (card_le_card ?_)
    intro X hx
    obtain ⟨inc, off⟩ := mem_sdiff.mp hx
    obtain ⟨sub, card⟩ := mem_powersetCard.mp inc
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨in_layer.mpr card, off⟩,
      subset_compl_iff_disjoint_left.mp sub⟩
  have high (X) (hx : X ∈ D) :
      2 * (H.filter fun Y => Disjoint X Y).card ≤ m + if X ∈ E then m else 0 := by
    have sz : Xᶜ.card = 2*r-1 := by
      rw [card_compl, Fintype.card_fin, in_layer.mp (mem_sdiff.mp hx).1]; omega
    have sub : (H.filter fun Y => Disjoint X Y) ⊆ Xᶜ.powersetCard (r-1) := by
      intro Y hy
      obtain ⟨u,v⟩ := mem_filter.mp hy
      exact mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_left.mpr v, uh _ u⟩
    split
    · have h := card_le_card sub
      rw [card_powersetCard, sz] at h
      unfold m
      omega
    next off =>
      rw [add_zero, show m = Xᶜ.card.choose (r-1) by rw [sz]]
      exact half_intersecting (by omega) sub fun Y y Z z =>
        cover _ hx off _ (mem_filter.mp y).1 _ (mem_filter.mp z).1
          (mem_filter.mp y).2 (mem_filter.mp z).2
  have total : 2 * H.card * m ≤ (D.card + E.card) * m := by
    have h := sum_le_sum high
    rw [← mul_sum, swap_count, sum_add_distrib, sum_ite_mem, sum_const_nat (fun _ _ => rfl : ∀ _ ∈ D, m = m),
      sum_const_nat (fun _ _ => rfl : ∀ _ ∈ D ∩ E, m = m)] at h
    have lower := sum_le_sum low
    rw [sum_const_nat (fun _ _ => rfl : ∀ _ ∈ H, m = m)] at lower
    rw [mul_assoc, add_mul]
    exact (Nat.mul_le_mul_left 2 lower).trans (h.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card inter_subset_right)) _))
  have le := Nat.le_of_mul_le_mul_right total (Nat.choose_pos (by omega))
  have eq : D.card + G.card = q.choose r := by
    rw [← layer_size, ← card_sdiff_add_card_eq_card
      (show G ⊆ layer q r from fun X hx => in_layer.mpr (ug X hx))]
  omega

private lemma price (hr : 2 ≤ r) (pop : q = 3*r-1) :
    (q-2).choose r ≤ 2 * star q 2 (r-1) := by
  let d := r-2
  let m := q-2
  have eq : r = d+2 := by omega
  have e : star q 2 (r-1) = m.choose d + (m+1).choose d := by
    have h := star_split q 2 (d+1)
    rw [show (q-2).choose (d+1) = m.choose (d+1) from rfl,
      show q.choose (d+1) = (m+1+1).choose (d+1) by rw [show m+1+1 = q by omega],
      Nat.choose_succ_succ', Nat.choose_succ_succ'] at h
    rw [show r-1 = d+1 by omega]
    omega
  have first := Nat.choose_succ_right_eq m d
  rw [show m-d = 2*d+3 by omega] at first
  have second := Nat.choose_succ_right_eq m (d+1)
  rw [show m-(d+1) = 2*(d+1) by omega] at second
  rw [e, eq]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < d+2 by omega)
  linarith only [second, first, Nat.mul_le_mul_right (d+2)
    (Nat.choose_le_choose d (Nat.le_succ m)), Nat.zero_le (m.choose d)]

/-- Intersecting lower families satisfy the full chord in all ranks,
even without insertion or shifting. -/
theorem chord_intersecting (hr : 2 ≤ r) (pop : q = 3*r-1)
    (ug : ∀ X ∈ G, X.card = r) (uh : ∀ Y ∈ H, Y.card = r-1)
    (guard : ∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2)
    (inter : ∀ Y ∈ H, ∀ Z ∈ H, ¬Disjoint Y Z) :
    G.card * star q 2 (r-1) + H.card * (q-2).choose r ≤ q.choose r * star q 2 (r-1) := by
  have cap := guard_incidence hr pop ug uh guard ∅
    (fun _ _ _ Y y Z z _ _ => inter Y y Z z)
  rw [card_empty, add_zero] at cap
  linarith only [Nat.mul_le_mul_right (star q 2 (r-1)) cap, Nat.mul_le_mul_left H.card (price hr pop)]

end Twin

/-- It suffices to prove LS on this interior range. Neither endpoint
needs strict slack in any disjoint-link inequality. -/
theorem ls_three_of_interior {r : ℕ} (hr : 2 ≤ r)
    (test : let q := 3*r-1
      ∀ G H : Family q, IsLeftShifted G → (∀ X ∈ G, X.card = r) →
        (∀ Y ∈ H, Y.card = r-1) → Completes G H →
        (∀ Y ∈ H, ¬ (G.filter fun X => Disjoint X Y).HasHypergraphMatching 2) →
        star q 2 r < G.card →
        2 * G.card + (2*r).choose r ≤ 2 * q.choose r →
        (2*r).choose r * star q 2 (r-1) < 2 * H.card * (q-2).choose r →
        G.card * star q 2 (r-1) + H.card * (q-2).choose r ≤ q.choose r * star q 2 (r-1)) :
    LSStatement 3 r := by
  apply (ls_iff_pairs 3 r).mpr
  intro q s G H sh ug uh ins guard
  have pop : q = 3*r-1 := rfl
  by_cases small : G.card ≤ star q 2 r
  · have hh : H.card ≤ star q 2 (r-1) := by
      have sz : (r-1)+1 ≤ q-2 := by omega
      have unif : ∀ X ∈ G, X.card = (r-1)+1 := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using ug
      have bd := link_chord (c := 0) (p := 1) sz (by decide) (by decide) unif uh ins
        (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using small)
      simpa using bd
    change G.card * star q 2 (r-1) + H.card * (q-2).choose r ≤ q.choose r * star q 2 (r-1)
    rw [← star_split q 2 r, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ small)
      ((Nat.mul_le_mul_right _ hh).trans_eq (Nat.mul_comm _ _))
  by_cases active : H.Nonempty
  · have miss := guard_missing (by omega) pop ug uh guard active
    by_cases large : (2*r).choose r * star q 2 (r-1) < 2 * H.card * (q-2).choose r
    · exact test G H sh ug uh ins guard (lt_of_not_ge small) miss large
    change G.card * star q 2 (r-1) + H.card * (q-2).choose r ≤ q.choose r * star q 2 (r-1)
    linarith only [Nat.mul_le_mul_right (star q 2 (r-1)) miss, le_of_not_gt large]
  have sub : G ⊆ layer q r := fun X m => in_layer.mpr (ug X m)
  have cap := card_le_card sub
  rw [layer_size] at cap
  rw [not_nonempty_iff_eq_empty.mp active, card_empty, zero_mul, add_zero]
  exact Nat.mul_le_mul_right _ cap

/-- The diagonal at rank two leaves no interior range. -/
theorem ls_three_two : LSStatement 3 2 := by
  apply ls_three_of_interior (by decide)
  intro q G H _ _ _ _ _ above cap
  have a : 7 < G.card := above
  have b : 2 * G.card + 6 ≤ 2 * 10 := cap
  omega

theorem ls_three_one : LSStatement 3 1 := by simp [LSStatement, Twin.star]

end Erdos1020

#print axioms Erdos1020.Twin.guard_half
#print axioms Erdos1020.Twin.guard_missing
#print axioms Erdos1020.Twin.guard_incidence
#print axioms Erdos1020.Twin.chord_intersecting
#print axioms Erdos1020.ls_three_of_interior
#print axioms Erdos1020.ls_three_two
#print axioms Erdos1020.ls_three_one
