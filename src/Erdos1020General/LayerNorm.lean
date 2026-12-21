import Erdos1020General.LayerCaps

/-! Quadratic bounds for mixtures of two disjoint averages. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m : ℕ} {a b c d p q : ℝ} {f g : Row n → ℝ}

def norm (j : ℕ) (f : Row n → ℝ) := ip j f f
def size2 (t : ℕ) (b : ℝ) (f g : Row n → ℝ) := blend b (norm t f) (norm (t-1) g)
def mean2 (t : ℕ) (b : ℝ) (f g : Row n → ℝ) := blend b (mean t f) (mean (t-1) g)
def dot2 (t : ℕ) (b : ℝ) (f g u v : Row n → ℝ) := blend b (ip t f u) (ip (t-1) g v)
def mode (n j : ℕ) := ratio j (n-j) 2

theorem norm_nn (j : ℕ) (f : Row n → ℝ) : 0 ≤ norm j f := nonneg _ _

theorem size_nn (hb : 0 ≤ b) (bb : b ≤ 1) (t : ℕ) (f g : Row n → ℝ) :
    0 ≤ size2 t b f g := blend_nn hb bb (norm_nn _ _) (norm_nn _ _)

theorem mode_nn (n j : ℕ) : 0 ≤ mode n j := ratio_nonneg _ _ _

theorem scale_norm (j : ℕ) (c : ℝ) (f : Row n → ℝ) :
    norm j (fun X => c*f X) = c^2*norm j f := by
  rw [norm,ip,scale,comm,scale,norm,ip]
  ring

theorem combination (j : ℕ) (a b : ℝ) (f g : Row n → ℝ) :
    norm j (fun X => a*f X+b*g X) =
      a^2*norm j f + 2*a*b*ip j f g + b^2*norm j g := by
  unfold norm ip
  rw [add,scale,scale,comm _ f,comm _ g,add,add,scale,scale,scale,scale,comm _ g f]
  ring

theorem cross_cost (p0 : 0 ≤ p) (q0 : 0 ≤ q) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (u : norm j f ≤ p*a) (v : norm j g ≤ q*b) :
    2*ip j f g ≤ p*b+q*a := by
  have t := (Exterior.ip_cauchy j f g).trans (mul_le_mul u v (norm_nn _ _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [t,sq_nonneg (p*b-q*a)]

theorem norm_blend (p0 : 0 ≤ p) (q0 : 0 ≤ q) (a0 : 0 ≤ a) (d0 : 0 ≤ d)
    (u : norm j f ≤ p*a) (v : norm j g ≤ q*d) (hb : 0 ≤ b) (bb : b ≤ 1) :
    norm j (fun X => blend b (f X) (g X)) ≤ blend b p q * blend b a d := by
  have h := cross_cost p0 q0 a0 d0 u v
  unfold blend
  rw [combination]
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (1-b)),
    mul_le_mul_of_nonneg_left v (sq_nonneg b),
    mul_le_mul_of_nonneg_left h (mul_nonneg (sub_nonneg.mpr bb) hb)]

theorem mode_K (r : ℕ) (room : r+j ≤ n) (h : Van univ r 2 f) :
    norm j (K r univ f) ≤ mode n j * mode n r * norm r f := by
  have t := cross_bound (show r+j ≤ (univ : Row n).card by simpa) 2 _ h
  rw [card_univ,Fintype.card_fin,factor,ratio,ratio,div_mul_div_comm] at t
  rw [mode,mode,ratio,ratio,div_mul_div_comm,mul_comm (j.descFactorial 2:ℝ)]
  exact t

def away (m t : ℕ) (b : ℝ) (f g : Row n → ℝ) (X : Row n) :=
  (m:ℝ)*blend b (K t univ f X) (K (t-1) univ g X)

def multiplier (n t : ℕ) (b : ℝ) := blend b (mode n t) (mode n (t-1))

theorem away_one (hb : 0 ≤ b) (bb : b ≤ 1)
    (u : Van univ t 2 f) (v : Van univ (t-1) 2 g) (room : t+j ≤ n) (m : ℕ) :
    norm j (away m t b f g) ≤ quad m n j * multiplier n t b * size2 t b f g := by
  have h := norm_blend (mul_nonneg (mode_nn _ _) (mode_nn _ _))
    (mul_nonneg (mode_nn _ _) (mode_nn _ _)) (norm_nn _ _) (norm_nn _ _)
    (mode_K t room u) (mode_K (t-1) (by omega : t-1+j ≤ n) v) hb bb
  unfold away
  rw [scale_norm]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  unfold quad multiplier size2 blend mode
  ring

#print axioms norm_blend
#print axioms mode_K
#print axioms away_one
end Erdos1020.Slice.TwoLayer
