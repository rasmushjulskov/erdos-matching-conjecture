import Erdos1020General.TriTests

/-! Shifted test functions. The first solves the exchange equation on the lower
layer, and is shifted by a minimum principle. The second is linear. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri
variable {α : Type*} [Fintype α] [DecidableEq α] [LT α] {r d e : ℕ}

/-- Moving a label down does not decrease `f`. -/
def Sh (a : ℕ) (f : Finset α → ℝ) : Prop :=
  ∀ x y : α, x < y → ∀ A : Finset α, A.card = a → y ∈ A → x ∉ A → f A ≤ f (insert x (A.erase y))

theorem swap_set {A : Finset α} {x y : α} (hy : y ∈ A) (hx : x ∉ A) :
    pl A (Equiv.swap x y) = insert x (A.erase y) := by
  have := pl_insert y (A.erase y) (Equiv.swap x y)
  rw [insert_erase hy, Equiv.swap_apply_right, pl_swap (A := A.erase y) (by simp [hx])] at this
  exact this

/-- Two shifted functions change in the same direction along every exchange. -/
theorem Sh.pair (tri : ∀ x y : α, x ≠ y → x < y ∨ y < x) {a : ℕ} {f g : Finset α → ℝ}
    (hf : Sh a f) (hg : Sh a g) {A : Finset α} (hA : A.card = a) {i j : α} (hi : i ∈ A) (hj : j ∉ A) :
    0 ≤ (f A - f (insert j (A.erase i))) * (g A - g (insert j (A.erase i))) := by
  have ne : i ≠ j := fun h => hj (h ▸ hi)
  rcases tri i j ne with h | h
  · set A' := insert j (A.erase i)
    have c : A'.card = a := by
      rw [card_insert_of_notMem (by simp [hj]), card_erase_add_one hi, hA]
    have back : insert i (A'.erase j) = A := by
      rw [erase_insert (by simp [hj]), insert_erase hi]
    have u := hf i j h A' c (mem_insert_self _ _) (by simp [A', ne])
    have v := hg i j h A' c (mem_insert_self _ _) (by simp [A', ne])
    rw [back] at u v
    exact mul_nonneg (by linarith) (by linarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hf j i h A hA hi hj])
      (by linarith [hg j i h A hA hi hj])

/-- Total change over all exchanges. -/
def lap (f : Finset α → ℝ) (A : Finset α) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ Aᶜ, (f A - f (insert j (A.erase i)))

theorem lap_pl (f : Finset α → ℝ) (A : Finset α) (τ : Equiv.Perm α) :
    lap (fun S => f (pl S τ)) A = lap f (pl A τ) := by
  unfold lap
  rw [sum_pl]
  refine sum_congr rfl fun i _ => ?_
  rw [← pl_compl, sum_pl]
  exact sum_congr rfl fun j _ => by beta_reduce; rw [pl_insert, pl_erase]

/-- Minimum principle. -/
theorem shifted_of_lap {a : ℕ} {f u : Finset α → ℝ} (hu : Sh a u)
    (h : ∃ m : ℝ, ∀ A : Finset α, A.card = a → lap f A = u A - m) : Sh a f := by
  obtain ⟨m, h⟩ := h
  intro x y lt A hA hy hx
  set τ := Equiv.swap x y
  let F : Finset α → ℝ := fun S => f S - f (pl S τ)
  let C := univ.filter fun S : Finset α => S.card = a ∧ x ∈ S ∧ y ∉ S
  have inv (S : Finset α) : pl (pl S τ) τ = S := by
    have := pl_symm S τ
    rwa [show τ.symm = τ from Equiv.symm_swap ..] at this
  have start : insert x (A.erase y) ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, mem_insert_self _ _, ?_⟩
    · rw [card_insert_of_notMem (by simp [hx]), card_erase_add_one hy, hA]
    · simp only [mem_insert, mem_erase, not_or]
      exact ⟨fun e => hx (e ▸ hy), by simp⟩
  suffices all : ∀ S ∈ C, 0 ≤ F S by
    have := all _ start
    have e : pl A τ = insert x (A.erase y) := swap_set hy hx
    change 0 ≤ f (insert x (A.erase y)) - f (pl (insert x (A.erase y)) τ) at this
    rw [← e, inv, e] at this
    linarith
  obtain ⟨S, hS, low⟩ := C.exists_min_image F ⟨_, start⟩
  suffices 0 ≤ F S from fun T hT => this.trans (low T hT)
  by_contra! neg
  obtain ⟨-, cS, xS, yS⟩ := mem_filter.mp hS
  have eS : pl S τ = insert y (S.erase x) := by
    unfold τ; rw [Equiv.swap_comm]; exact swap_set xS yS
  have cS' : (pl S τ).card = a := by rw [card_pl, cS]
  have pos : 0 ≤ lap F S := by
    have e : lap F S = lap f S - lap (fun S => f (pl S τ)) S := by
      unfold lap F
      simp_rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e, lap_pl, h S cS, h _ cS']
    have := hu x y lt (pl S τ) cS' (by rw [eS]; exact mem_insert_self _ _)
      (by rw [eS]; simp only [mem_insert, mem_erase, not_or]; exact ⟨fun e => yS (e ▸ xS), by simp⟩)
    rw [← swap_set (x := x) (y := y) (A := pl S τ) (by rw [eS]; exact mem_insert_self _ _)
      (by rw [eS]; simp only [mem_insert, mem_erase, not_or]; exact ⟨fun e => yS (e ▸ xS), by simp⟩),
      inv] at this
    linarith
  have ne : x ≠ y := fun e => yS (e ▸ xS)
  have flip : F (pl S τ) = - F S := by unfold F; rw [inv]; ring
  have le (i) (hi : i ∈ S) (j) (hj : j ∈ Sᶜ) : F S - F (insert j (S.erase i)) ≤ 0 := by
    have hj := mem_compl.mp hj
    have ij : i ≠ j := fun e => hj (e ▸ hi)
    set S' := insert j (S.erase i)
    have c' : S'.card = a := by
      rw [card_insert_of_notMem (by simp [hj]), card_erase_add_one hi, cS]
    by_cases a1 : i = x <;> by_cases a2 : j = y
    · have : S' = pl S τ := by rw [eS, ← a1, ← a2]
      rw [this, flip]; linarith
    · have : pl S' τ = S' := pl_swap (by
        simp only [S', mem_insert, mem_erase]
        subst a1; simp [yS, ij, Ne.symm a2])
      have : F S' = 0 := by unfold F; rw [this, sub_self]
      linarith
    · have : pl S' τ = S' := pl_swap (by
        simp only [S', mem_insert, mem_erase]
        subst a2; simp [xS, Ne.symm a1])
      have : F S' = 0 := by unfold F; rw [this, sub_self]
      linarith
    · have : S' ∈ C := mem_filter.mpr ⟨mem_univ _, c', by simp [S', xS, Ne.symm a1], by
        simp [S', yS, Ne.symm a2]⟩
      linarith [low S' this]
  have lt0 : lap F S < 0 := by
    unfold lap
    refine sum_neg' (fun i hi => sum_nonpos (le i hi)) ⟨x, xS, ?_⟩
    refine sum_neg' (le x xS) ⟨y, mem_compl.mpr yS, ?_⟩
    rw [← eS, flip]; linarith
  linarith

/-- The total of a shifted function over one-point extensions is shifted. -/
theorem Sh.lower {a : ℕ} {f : Finset α → ℝ} (h : Sh (a+1) f) :
    Sh a fun A => ∑ j ∈ Aᶜ, f (insert j A) := by
  intro x y lt A hA hy hx
  beta_reduce
  have ne : x ≠ y := fun e => hx (e ▸ hy)
  set A' := insert x (A.erase y)
  have yA' : y ∉ A' := by simp [A', ne.symm]
  have hs : A'ᶜ.erase y = Aᶜ.erase x := by
    ext z; simp only [A', mem_erase, mem_compl, mem_insert, not_or, not_and]
    constructor
    · rintro ⟨p, q, s⟩; exact ⟨q, fun m => p (by_contra fun k => s k m)⟩
    · rintro ⟨p, q⟩; exact ⟨fun e => q (e ▸ hy), p, fun _ m => q m⟩
  rw [← add_sum_erase _ _ (mem_compl.mpr hx), ← add_sum_erase _ _ (mem_compl.mpr yA'), hs]
  have e : insert y A' = insert x A := by
    unfold A'; rw [insert_comm, insert_erase hy]
  rw [e]
  refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
  obtain ⟨jx, jA⟩ := mem_erase.mp hj
  have jA := mem_compl.mp jA
  have jy : j ≠ y := fun e => jA (e ▸ hy)
  have := h x y lt (insert j A) (by rw [card_insert_of_notMem jA, hA]) (mem_insert_of_mem hy)
    (by simp [jx.symm, hx])
  rwa [erase_insert_of_ne jy, insert_comm x j] at this
#print axioms shifted_of_lap
#print axioms Sh.lower
end Erdos1020.Tri
