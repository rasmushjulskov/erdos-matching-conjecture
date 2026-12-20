import Erdos1020General.TwinSections
import Mathlib.Order.Interval.Finset.Fin

/-! The two-layer inequality for graphs. A missing pair on the reverse
diagonal of a shifted graph excludes a whole family of pairs above it. -/

namespace Erdos1020
open Finset Twin
namespace GraphChord

variable {n k : ℕ} {G H : Family n}

/-- Lower both endpoints, preserving their order. -/
lemma lower (sh : IsLeftShifted G) {a b u v : Fin n} (ab : a < b)
    (uv : u < v) (au : a ≤ u) (bv : b ≤ v) (hu : ({u,v} : Finset _) ∈ G) :
    ({a,b} : Finset _) ∈ G := by
  have av : a < v := lt_of_le_of_lt au uv
  have h : ({a,v} : Finset _) ∈ G := by
    rcases au.eq_or_lt with rfl | lt
    · exact hu
    have h := sh a u lt _ hu (by simp) (by simp [lt.ne, av.ne])
    rwa [erase_insert (by simp [uv.ne])] at h
  rcases bv.eq_or_lt with rfl | lt
  · exact h
  rw [pair_comm] at h ⊢
  have f := sh b v lt _ h (by simp) (by simp [lt.ne, ab.ne'])
  rwa [erase_insert (by simp [av.ne'])] at f

private def skip (w : Fin n) (i : ℕ) : ℕ := if i < w.val then i else i+1

private lemma strict (w : Fin n) : StrictMono (skip w) := by
  intro i j ij
  unfold skip
  split_ifs <;> omega

/-- In the absence of a perfect matching off w, a pair {i,n−i} is missing. -/
theorem pivot (nk : n = 2*k-1) (sh : IsLeftShifted G) (w : Fin n)
    (free : ¬ (G.filter fun e => Disjoint e {w}).HasHypergraphMatching (k-1)) :
    ∃ i j : Fin n, 1 ≤ i.val ∧ i.val < k ∧ j.val = n-i.val ∧ ({i,j} : Finset _) ∉ G := by
  classical
  by_contra! contra
  let a : Fin (k-1) → Fin n := fun i =>
    ⟨skip w i.val, by unfold skip; split <;> omega⟩
  let b : Fin (k-1) → Fin n := fun i =>
    ⟨skip w (n-2-i.val), by unfold skip; split <;> omega⟩
  let e (i : Fin (k-1)) := ({a i, b i} : Finset (Fin n))
  have dis : ∀ i j, i ≠ j → Disjoint (e i) (e j) := by
    intro i j ne
    apply disjoint_left.mpr
    intro x h g
    simp only [e, mem_insert, mem_singleton] at h g
    rcases h with rfl | rfl <;> rcases g with g | g <;>
      have t := (strict w).injective (congrArg Fin.val g) <;> omega
  have inj : Function.Injective e := by
    intro i j eq
    by_contra ne
    exact disjoint_left.mp (dis i j ne) (show a i ∈ e i by simp [e]) (by rw [← eq]; simp [e])
  apply free
  refine ⟨univ.image e, ?_, by rw [card_image_of_injective _ inj]; simp, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨?_, ?_⟩
    · let u : Fin n := ⟨i.val+1, by omega⟩
      let v : Fin n := ⟨n-1-i.val, by omega⟩
      have h := contra u v (by simp [u]) (by dsimp [u]; omega) (by dsimp [v,u]; omega)
      exact lower sh (show a i < b i from strict w (by omega)) (by change i.val + 1 < n-1-i.val; omega)
        (by change skip w i.val ≤ i.val+1; unfold skip; split <;> omega) (by change skip w (n-2-i.val) ≤ n-1-i.val; unfold skip; split <;> omega) h
    · have h (z : ℕ) : skip w z ≠ w.val := by unfold skip; split <;> omega
      have ha : a i ≠ w := fun he => h _ (congrArg Fin.val he)
      have hb : b i ≠ w := fun he => h _ (congrArg Fin.val he)
      simp [disjoint_singleton_right, e, ha.symm, hb.symm]
  · intro p hp q hq ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hq
    exact dis i j (fun eq => ne (congrArg e eq))

lemma sorted {e : Finset (Fin n)} (h : e.card = 2) :
    ∃ a b, a < b ∧ e = {a,b} := by
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp h
  rcases ne.lt_or_gt with l | l
  · exact ⟨a,b,l,rfl⟩
  exact ⟨b,a,l,pair_comm a b⟩

lemma first {i j : Fin n} (sh : IsLeftShifted G) (ins : Completes G H)
    (uh : ∀ a ∈ H, a.card = 1) (ij : i < j) (miss : ({i,j} : Finset _) ∉ G) :
    H.card ≤ i.val := by
  have sub : H ⊆ powersetCard 1 (Iio i) := by
    intro e he
    obtain ⟨a,rfl⟩ := card_eq_one.mp (uh _ he)
    apply mem_powersetCard.mpr
    refine ⟨singleton_subset_iff.mpr (mem_Iio.mpr ?_),card_singleton a⟩
    by_contra! h
    apply miss
    rcases lt_or_ge a j with aj | ja
    · have h' := ins _ he j (by simp [aj.ne'])
      rw [pair_comm] at h'
      exact lower sh ij aj h le_rfl h'
    · have ia := lt_of_lt_of_le ij ja
      exact lower sh ij ia le_rfl ja (ins _ he i (by simp [ia.ne]))
  simpa only [card_powersetCard, Fin.card_Iio, Nat.choose_one_right] using card_le_card sub

lemma rectangle {i j : Fin n} (sh : IsLeftShifted G) (ug : ∀ e ∈ G, e.card = 2)
    (ij : i < j) (miss : ({i,j} : Finset _) ∉ G) :
    G.card + ((n-i.val).choose 2 - (j.val-i.val).choose 2) ≤ n.choose 2 := by
  let R := powersetCard 2 (Ici i) \ powersetCard 2 (Ico i j)
  have dis : Disjoint G R := by
    refine disjoint_left.mpr fun e he hr => ?_
    obtain ⟨a,b,ab,rfl⟩ := sorted (ug _ he)
    obtain ⟨h, r⟩ := mem_sdiff.mp hr
    have ia := mem_Ici.mp ((mem_powersetCard.mp h).1 (show a ∈ ({a,b} : Finset _) by simp))
    have jb : j ≤ b := by
      by_contra! bj
      apply r
      refine mem_powersetCard.mpr ⟨?_, ug _ he⟩
      simp only [insert_subset_iff, singleton_subset_iff, mem_Ico]
      exact ⟨⟨ia,ab.trans bj⟩,le_trans ia ab.le,bj⟩
    exact miss (lower sh ij ab ia jb he)
  have sub : G ∪ R ⊆ layer n 2 := by
    intro e he
    rw [in_layer]
    rcases mem_union.mp he with h | h
    · exact ug _ h
    exact (mem_powersetCard.mp (mem_sdiff.mp h).1).2
  have size := card_le_card sub
  have inc : powersetCard 2 (Ico i j) ⊆ powersetCard 2 (Ici i) := by
    intro e he
    obtain ⟨h,h'⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨fun _ h₁ => mem_Ici.mpr (mem_Ico.mp (h h₁)).1,h'⟩
  rw [card_union_of_disjoint dis, layer_size, show R.card = _ from card_sdiff_of_subset inc,
    card_powersetCard, card_powersetCard, Fin.card_Ici, Fin.card_Ico] at size
  exact size

lemma twice (n : ℕ) : n.choose 2 * 2 = n * (n-1) := by
  simpa only [Nat.choose_one_right] using Nat.choose_succ_right_eq n 1

private lemma area {i j : ℕ} (nk : n = 2*k-1)
    (hi : 1 ≤ i) (ik : i < k) (hj : j = n-i) :
    k*i ≤ ((n-i).choose 2 - (j-i).choose 2)*2 := by
  let z := j-i-1
  have p : n-i = z+1+i := by unfold z; omega
  have q : j-i = z+1 := by unfold z; omega
  have h : k ≤ z+1+i := by omega
  rw [Nat.sub_mul, twice, twice, p, q, show z+1+i-1 = z+i by omega, Nat.add_sub_cancel]
  have mm := Nat.mul_le_mul_right i h
  have m : k*i + (z+1)*z ≤ (z+1+i)*(z+i) := by nlinarith
  omega

theorem estimate (nk : n = 2*k-1) (sh : IsLeftShifted G)
    (ug : ∀ a ∈ G, a.card = 2) (uh : ∀ a ∈ H, a.card = 1) (ins : Completes G H)
    (free : ∀ a ∈ H, ¬ (G.filter fun b => Disjoint b a).HasHypergraphMatching (k-1)) :
    G.card * 2 + k * H.card ≤ n.choose 2 * 2 := by
  by_cases emp : H = ∅
  · have sub : G ⊆ layer n 2 := fun _ h => in_layer.mpr (ug _ h)
    simpa [emp,layer_size] using Nat.mul_le_mul_right 2 (card_le_card sub)
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨w,rfl⟩ := card_eq_one.mp (uh _ ha)
  obtain ⟨i,j,hi,ik,hj,miss⟩ := pivot nk sh w (free _ ha)
  have ij : i < j := by omega
  have b := Nat.mul_le_mul_left k (first sh ins uh ij miss)
  have h := area nk hi ik hj
  have f := rectangle sh ug ij miss
  omega

end GraphChord

/-- All forbidden matching sizes at rank two. -/
theorem ls_graph (k : ℕ) (hk : 2 ≤ k) : LSStatement k 2 := by
  rw [ls_iff_pairs]
  intro q s G H sh ug uh ins free
  have nk : q = 2*k-1 := by unfold q; omega
  have qs : q-s = k := by unfold s; omega
  have star_eq : Twin.star q s (2-1) = k-1 := by
    change q.choose 1 - (q-s).choose 1 = k-1
    rw [qs, Nat.choose_one_right, Nat.choose_one_right]
    omega
  rw [star_eq, qs]
  have bound := GraphChord.estimate nk sh ug uh ins free
  have h := Nat.mul_le_mul_right (k-1) bound
  have eq := congrArg (H.card * ·) (GraphChord.twice k)
  nlinarith

#print axioms ls_graph
end Erdos1020
