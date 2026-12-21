import Erdos1020General.LayerAffine

/-! The centred operator norm on pairs of layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m : ℕ} {f g : Row n → ℝ} {a b : ℝ}

def var2 (t : ℕ) (b : ℝ) (f g : Row n → ℝ) := size2 t b f g - mean2 t b f g ^ 2

def top (m t : ℕ) (b : ℝ) (f g : Row n → ℝ) := op m t t b f g f
def bottom (m t : ℕ) (b : ℝ) (f g : Row n → ℝ) := op m t (t-1) b f g g

def drift (m : ℕ) := (m:ℝ)+damp m

theorem Size.decompose (s : Size m t n) (hj : 1 ≤ j) (jt : j ≤ t)
    (b : ℝ) (f g h : Row n → ℝ) :
    mean (j+1) (op m t j b f g h) = constant m t j b f g h ∧
    norm (j+1) (op m t j b f g h) = (constant m t j b f g h)^2 +
      variance (j+1) (co m t j b (coeff t f) (coeff (t-1) g) (coeff j h)) +
      norm (j+1) (op m t j b (rest t f) (rest (t-1) g) (rest j h)) := by
  have room := s.room
  have ht := s.ht
  have a : t+(j+1) ≤ n := by omega
  have r : t < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  exact affine (by omega) (by omega) (co_zero (sum_coeff _ _) (sum_coeff _ _) (sum_coeff _ _) _ _ _ _)
    (van_op a (van_rest (by omega) r _) (van_rest (by omega) (by omega) _)
      (van_rest hj (by omega) _) _ _) (fun X hx => op_affine a _ _ _ _ _ hx)

theorem Size.out_mean (s : Size m t n) (b : ℝ) (f g : Row n → ℝ) :
    mean2 (t+1) b (top m t b f g) (bottom m t b f g) = drift m * mean2 t b f g := by
  have h := s.ht
  have v := (s.decompose (by omega : 1 ≤ t-1) (by omega) b f g g).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at v
  rw [mean2,top,bottom,Nat.add_sub_cancel,(s.decompose (by omega) le_rfl b f g f).1,v]
  unfold constant mean2 drift blend
  ring

theorem constant_bound (m : ℕ) (hb : 0 ≤ b) (bb : b ≤ 1) (u v : ℝ) :
    let w := blend b u v
    blend b ((m*w+damp m*u)^2) ((m*w+damp m*v)^2) - (drift m*w)^2 ≤
      allowance m^2 * (blend b (u^2) (v^2)-w^2) := by
  have z : 0 ≤ blend b (u^2) (v^2)-(blend b u v)^2 := by
    unfold blend
    linarith only [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr bb)) (sq_nonneg (u-v))]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (allowance_lo m) z)
  unfold drift blend
  ring

theorem Size.operator (s : Size m t n) (hb : 1/3 ≤ b) (bb : b ≤ 1)
    (two : m = 2 → b = 1/2) (f g : Row n → ℝ) :
    var2 (t+1) b (top m t b f g) (bottom m t b f g) ≤ allowance m^2*var2 t b f g := by
  have h := s.ht
  have r := s.room
  have t0 : t < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have u := (s.decompose (by omega : 1 ≤ t) le_rfl b f g f).2
  have v := (s.decompose (by omega : 1 ≤ t-1) (by omega) b f g g).2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at v
  have z := s.higher hb bb two (van_rest (by omega) t0 f)
    (van_rest (by omega : 0 < t-1) (by omega) g)
  have first := s.co_bound hb bb two (coeff t f) (coeff (t-1) g)
  have cost := constant_bound m (by linarith : 0 ≤ b) bb (mean t f) (mean (t-1) g)
  rw [var2,var2,s.out_mean,size2,size2,top,bottom,Nat.add_sub_cancel,u,v,
    input (by omega) (by omega) f,input (by omega) (by omega) g]
  unfold constant mean2
  unfold size2 at z
  dsimp only [blend] at z first cost ⊢
  linarith only [z,first,cost]

#print axioms Size.out_mean
#print axioms Size.operator
end Erdos1020.Slice.TwoLayer
