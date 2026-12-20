/-
Companion proof excerpts adapted in TwinColex, TwinSections and TwinShift

MIT License

Copyright (c) 2026 Rasmus Hjulskov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Erdos1020General.TwinSections

/-! A discrete Lovász bound between consecutive binomial coefficients.
Adapted from TwinEndColex and TwinEndShadow (Rasmus Hjulskov, 2026).
The crucial refinement is to count extensions in the supporting (t+1)-block,
instead of the entire ground set. This gives the exact secant slope. -/

namespace Erdos1020.Twin
open Finset Finset.Colex
open scoped FinsetFamily
variable {n k t : ℕ} {A : Family n}

private theorem initial {v : ℕ} (h : v ≤ n.choose k) :
    ∃ B : Family n, B.card = v ∧ IsInitSeg B k := by
  induction v with
  | zero => exact ⟨∅, rfl, by simp [IsInitSeg, Set.Sized]⟩
  | succ v ih =>
    obtain ⟨U, sz, iU⟩ := ih (by omega)
    have ex : (layer n k \ U).Nonempty := by
      rw [sdiff_nonempty]
      intro sub
      have t := card_le_card sub
      rw [layer_size, sz] at t
      omega
    obtain ⟨a, ma, low⟩ := exists_min_image _ toColex ex
    obtain ⟨ha, nu⟩ := mem_sdiff.mp ma
    refine ⟨insert a U, by rw [card_insert_of_notMem nu, sz], ?_, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | m
      · exact in_layer.mp ha
      exact iU.1 m
    rintro b c hb ⟨lt, cc⟩
    apply mem_insert_of_mem
    rcases mem_insert.mp hb with rfl | m
    · by_contra x
      exact lt.not_ge (low _ (mem_sdiff.mpr ⟨in_layer.mpr cc, x⟩))
    exact iU.2 m ⟨lt, cc⟩

private theorem block (h : t ≤ n) (k : ℕ) :
    ∃ S : Finset (Fin n), S.card = t ∧ IsInitSeg (S.powersetCard k) k := by
  rcases h.eq_or_lt with rfl | lt
  · refine ⟨univ, by simp, Set.sized_powersetCard _ _, ?_⟩
    exact fun _ _ _ p => mem_powersetCard.mpr ⟨subset_univ _, p.2⟩
  let z : Fin n := ⟨t, lt⟩
  refine ⟨Iio z, Fin.card_Iio z, Set.sized_powersetCard _ _, ?_⟩
  rintro a b ha ⟨p, cb⟩
  have d := (mem_powersetCard.mp ha).1
  exact mem_powersetCard.mpr ⟨fun x hx =>
    mem_Iio.mpr (forall_lt_mono p.le (fun _ m => mem_Iio.mp (d m)) x hx), cb⟩

private theorem nested {B : Family n} (ia : IsInitSeg A k) (ib : IsInitSeg B k)
    (h : A.card ≤ B.card) : A ⊆ B := by
  rcases ia.total ib with p | p
  · exact p
  exact (eq_of_subset_of_card_le p h).symm.subset

private theorem touch (H T : Family n) {p q : ℕ}
    (l : ∀ a ∈ H, p ≤ (T.filter fun b => b ⊆ a).card)
    (u : ∀ b ∈ T, (H.filter fun a => b ⊆ a).card ≤ q) :
    H.card*p ≤ T.card*q := by
  calc
    H.card*p = ∑ _x ∈ H, p := by simp
    _ ≤ ∑ a ∈ H, (T.filter fun b => b ⊆ a).card := sum_le_sum l
    _ = ∑ b ∈ T, (H.filter fun a => b ⊆ a).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ T, q := sum_le_sum u
    _ = T.card*q := by simp

private theorem block_shadow {S : Finset (Fin n)} (sz : k+1 ≤ S.card)
    (sub : S.powersetCard (k+1) ⊆ A) :
    S.powersetCard k ⊆ ∂ A := by
  intro b hb
  obtain ⟨d, h⟩ := mem_powersetCard.mp hb
  obtain ⟨x, hx⟩ := sdiff_nonempty.mpr (show ¬S ⊆ b by
    intro w
    have t := card_le_card w
    omega)
  obtain ⟨sx, nx⟩ := mem_sdiff.mp hx
  have m : insert x b ∈ S.powersetCard (k+1) :=
    mem_powersetCard.mpr ⟨insert_subset sx d, by rw [card_insert_of_notMem nx, h]⟩
  simpa only [erase_insert nx] using erase_mem_shadow (sub m) (mem_insert_self x b)

/-- Count deletions outside the chosen block, keeping one fixed outsider. -/
private theorem beyond {S T : Finset (Fin n)} (sz : k+1 ≤ S.card)
    (u : (A : Set (Finset (Fin n))).Sized (k+1)) (sub : S.powersetCard (k+1) ⊆ A)
    (cap : A ⊆ T.powersetCard (k+1)) :
    (A.card-S.card.choose (k+1))*k ≤ ((∂ A).card-S.card.choose k)*(T.card-k) := by
  rw [← card_powersetCard, ← card_powersetCard, ← card_sdiff_of_subset sub,
      ← card_sdiff_of_subset (block_shadow sz sub)]
  apply touch
  · intro a ha
    obtain ⟨ma, na⟩ := mem_sdiff.mp ha
    have ca := u ma
    obtain ⟨i, hi⟩ := sdiff_nonempty.mpr (show ¬a ⊆ S from fun e =>
      na (mem_powersetCard.mpr ⟨e, ca⟩))
    obtain ⟨ia, is⟩ := mem_sdiff.mp hi
    have e : ((a.erase i).image a.erase).card = k := by
      rw [card_image_of_injOn (a.erase_injOn.mono (coe_subset.mpr (erase_subset _ _))),
        card_erase_of_mem ia, ca]
      omega
    apply e.ge.trans
    apply card_le_card
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    obtain ⟨ne, xa⟩ := mem_erase.mp hx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨erase_mem_shadow ma xa, ?_⟩, erase_subset _ _⟩
    exact fun h => is ((mem_powersetCard.mp h).1 (mem_erase.mpr ⟨ne.symm, ia⟩))
  · intro b hb
    have cb : b.card = k := by simpa using u.shadow (mem_sdiff.mp hb).1
    have bt : b ⊆ T := by
      obtain ⟨a, ma, x, _, rfl⟩ := mem_shadow_iff.mp (mem_sdiff.mp hb).1
      exact (erase_subset _ _).trans (mem_powersetCard.mp (cap ma)).1
    have e : ((T \ b).image fun x => insert x b).card = T.card-k := by
      rw [card_image_of_injOn ((insert_inj_on' b).mono
        (show (↑(T \ b) : Set (Fin n)) ⊆ ↑bᶜ from fun _ h =>
          mem_compl.mpr (mem_sdiff.mp h).2)), card_sdiff_of_subset bt, cb]
    apply le_trans _ e.le
    apply card_le_card
    intro a ha
    obtain ⟨ma, ba⟩ := mem_filter.mp ha
    have ca := u (mem_sdiff.mp ma).1
    obtain ⟨x, hx, rfl⟩ := exists_eq_insert_iff.mpr ⟨ba, by omega⟩
    have xt := (mem_powersetCard.mp (cap (mem_sdiff.mp ma).1)).1 (mem_insert_self _ _)
    exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨xt, hx⟩, rfl⟩

theorem secant (ht : t < n) (sz : k+1 ≤ t)
    (u : (A : Set (Finset (Fin n))).Sized (k+1))
    (lo : t.choose (k+1) ≤ A.card) (hi : A.card ≤ (t+1).choose (k+1)) :
    t.choose k * (t+1-k) + A.card * k ≤
      (∂ A).card * (t+1-k) + t.choose (k+1) * k := by
  obtain ⟨B, eq, init⟩ := initial (hi.trans (Nat.choose_le_choose _ ht))
  have kk := kruskal_katona u eq.le init
  obtain ⟨S, cs, iseg⟩ := block ht.le (k+1)
  obtain ⟨T, ct, it⟩ := block (show t+1 ≤ n from ht) (k+1)
  have sub := nested iseg init (by rwa [card_powersetCard, cs, eq])
  have cap := nested init it (by rwa [card_powersetCard, ct, eq])
  have size : k+1 ≤ S.card := cs.symm ▸ sz
  have h := beyond size init.1 sub cap
  have l := card_le_card (block_shadow size sub)
  rw [card_powersetCard, cs] at l
  rw [cs, ct, eq, Nat.sub_mul, Nat.sub_mul] at h
  have h₁ := Nat.mul_le_mul_right k lo
  have h₂ := Nat.mul_le_mul_right (t+1-k) l
  have h₃ := Nat.mul_le_mul_right (t+1-k) kk
  omega

end Erdos1020.Twin
#print axioms Erdos1020.Twin.secant
