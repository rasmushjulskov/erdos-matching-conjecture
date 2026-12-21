import Erdos1020General.TraceLaw

/-! Conditional on at least one mark, removing exterior labels decreases
the expected failure when the failure profile is decreasing. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n s p q i j m : ℕ} {M T : Row n}

theorem binom_order (h : p ≤ q) (e : i ≤ j) :
    p.choose j * q.choose i ≤ p.choose i * q.choose j := by
  apply (Nat.mul_le_mul_right_iff (Nat.choose_pos e)).mp
  calc
    _ = p.choose i * q.choose i * (p-i).choose (j-i) := by
      rw [mul_right_comm,Nat.choose_mul e]; ring
    _ ≤ p.choose i * q.choose i * (q-i).choose (j-i) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le_sub_right h i))
    _ = _ := by rw [mul_assoc (p.choose i),← Nat.choose_mul e]; ring

theorem chance_order (h : p ≤ q) (s m : ℕ) (e : i ≤ j) :
    chance s m p i * chance s m q j ≤ chance s m q i * chance s m p j := by
  have t : (p.choose (s-i):ℝ) * q.choose (s-j) ≤ q.choose (s-i) * (p.choose (s-j):ℝ) := by
    rw [mul_comm (q.choose (s-i):ℝ)]
    exact_mod_cast binom_order h (Nat.sub_le_sub_left e s)
  unfold chance
  rw [div_mul_div_comm,div_mul_div_comm,mul_comm ((m+q).choose s:ℝ)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left t (by positivity :
    0 ≤ (m.choose i:ℝ)*m.choose j)]

theorem opposite (I : Finset ℕ) (a b f : ℕ → ℝ)
    (ord : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → a i*b j ≤ b i*a j)
    (dec : ∀ i ∈ I, ∀ j ∈ I, i ≤ j → f j ≤ f i) :
    (∑ i ∈ I, a i*f i)*(∑ j ∈ I, b j) ≤ (∑ i ∈ I, b i*f i)*(∑ j ∈ I, a j) := by
  have pair (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      a i*f i*b j + b i*(a j*f j) ≤ b i*f i*a j + a i*(b j*f j) := by
    rcases le_total i j with u | u
    · linarith only [mul_nonneg (sub_nonneg.mpr (ord i hi j hj u))
        (sub_nonneg.mpr (dec i hi j hj u))]
    linarith only [mul_nonneg (sub_nonneg.mpr (ord j hj i hi u))
      (sub_nonneg.mpr (dec j hj i hi u))]
  have t := sum_le_sum (s := I) fun i hi => sum_le_sum (s := I) fun j hj => pair i hi j hj
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at t
  linarith only [t]

theorem hits_order (hp : s ≤ p) (hq : p ≤ T.card) (hd : Disjoint M T)
    (f : Row n → ℝ)
    (dec : ∀ i ∈ Icc 1 (min s M.card), ∀ j ∈ Icc 1 (min s M.card), i ≤ j →
      block s j M f T ≤ block s i M f T) :
    hits s p M f T * (1-avoid s M.card T.card) ≤
      hits s T.card M f T * (1-avoid s M.card p) := by
  obtain ⟨U,mem⟩ := powersetCard_nonempty.mpr hq
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
  have t := total (hd.mono_right sub) (show s ≤ U.card by omega)
  rw [sz] at t
  rw [← total hd (hp.trans hq),← t]
  exact opposite _ _ _ (fun j => block s j M f T)
    (fun _ _ _ _ h => chance_order hq s M.card h) dec

#print axioms binom_order
#print axioms hits_order
end Erdos1020.Slice.Traces
