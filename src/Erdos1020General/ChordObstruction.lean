import Erdos1020General.ChordLocal

/-! Reduction to an admissible equality pair with a genuine exterior row
and a missing upper row. Both tests concern only the Boolean upper layer. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

variable {n k r : ℕ} {G : Family n} {H : Row n → ℝ}

def Exterior (k : ℕ) (G : Family n) : Prop :=
  ∃ X ∈ G, ∀ i ∈ X, k-1 ≤ i.val

structure Obstruction (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Prop
    extends OnLine k r G H where
  miss : mean r (ind G) < 1
  exterior : Exterior k G

def Excludes (k r : ℕ) : Prop :=
  ∀ (G : Family (k*r-1)) (H : Row (k*r-1) → ℝ), ¬ Obstruction k r G H

theorem exterior_of_uncovered (room : k-1 < n) (h : ¬ Covered k G) : Exterior k G := by
  let i : Fin n := ⟨k-1,room⟩
  have e : ¬ ∀ X ∈ G, ¬ Disjoint X (Iio i) :=
    fun a => h ⟨Iio i,Fin.card_Iio i,a⟩
  push Not at e
  obtain ⟨X,hx,d⟩ := e
  exact ⟨X,hx,fun j hj => le_of_not_gt fun lt =>
    disjoint_left.mp d hj (mem_Iio.mpr (show j < i from lt))⟩

theorem shifted_star (room : r ≤ n-(k-1)) (hr : 1 ≤ r)
    (sh : IsLeftShifted G) (st : IsStar k r G) : ¬ Exterior k G := by
  rintro ⟨X,hx,away⟩
  obtain ⟨T,sz,e⟩ := st
  obtain ⟨i,hi,it⟩ := not_disjoint_iff.mp ((e X).mp hx).2
  have big := away i hi
  have cap : k-1 < n := big.trans_lt i.isLt
  let j : Fin n := ⟨k-1,cap⟩
  have miss : ¬ Iio j ⊆ T := by
    intro sub
    have eq := eq_of_subset_of_card_le sub (by rw [sz,Fin.card_Iio])
    have lt := mem_Iio.mp (eq.symm ▸ it : i ∈ Iio j)
    exact (not_lt_of_ge big) lt
  obtain ⟨a,ha,off⟩ := not_subset.mp miss
  have ai : a < i := lt_of_lt_of_le (mem_Iio.mp ha) big
  obtain ⟨Y,sub,cy⟩ := exists_subset_card_eq
    (show r-1 ≤ (insert a T)ᶜ.card by
      rw [card_compl,Fintype.card_fin,card_insert_of_notMem off,sz]; omega)
  obtain ⟨ay,dis⟩ := disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp sub)
  have iy := disjoint_left.mp dis it
  have gy := (e (insert i Y)).mpr ⟨by rw [card_insert_of_notMem iy,cy]; omega,
    fun d => disjoint_left.mp d (mem_insert_self _ _) it⟩
  have ga := sh a i ai _ gy (mem_insert_self _ _) (by simp [ai.ne,ay])
  rw [erase_insert iy] at ga
  exact ((e _).mp ga).2 (disjoint_insert_left.mpr ⟨off,dis.symm⟩)

theorem missing_iff (u : ∀ X ∈ G, X.card = r) (room : r ≤ n) :
    mean r (ind G) < 1 ↔ G ≠ Twin.layer n r := by
  have pos : (0:ℝ) < n.choose r := by exact_mod_cast Nat.choose_pos room
  have sub : G ⊆ Twin.layer n r := fun _ h => Twin.in_layer.mpr (u _ h)
  rw [mean,← density_mean u,density,div_lt_one pos]
  constructor
  · intro h eq
    rw [eq,Twin.layer_size] at h
    exact h.false
  intro h
  have e : G.card < (Twin.layer n r).card :=
    lt_of_not_ge (fun le => h (eq_of_subset_of_card_le sub le))
  rw [Twin.layer_size] at e
  exact_mod_cast e

theorem excludes_iff (hk : 2 ≤ k) (hr : 2 ≤ r) :
    Excludes k r ↔ Classifies k r := by
  have room := ChordCut.room hk hr rfl
  have rn := room.trans (Nat.sub_le _ _)
  constructor
  · intro ex G H h
    by_cases full : G = Twin.layer (k*r-1) r
    · exact .inl full
    right
    have cov : Covered k G := by
      by_contra uncovered
      exact ex _ H ⟨h,(missing_iff h.uniform rn).mpr full,
        exterior_of_uncovered (by omega) uncovered⟩
    exact cov.full h.uniform (h.at_star hk hr rfl)
  intro c G H h
  rcases c G H h.toOnLine with full | star
  · exact (missing_iff h.uniform rn).mp h.miss full
  exact shifted_star room (by omega) h.shifted star h.exterior

#print axioms shifted_star
#print axioms excludes_iff
end Erdos1020.Slice
