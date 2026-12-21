import Erdos1020General.SizeFlag

/-! Norm estimates under the same ordered pair law used to define all local moments. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

variable {w f g : Row n → Row n → ℝ} {a b d : ℝ}

theorem abs_joint (r : ℕ) (f : Row n → Row n → ℝ) :
    |JointAvg r f| ≤ JointAvg r (fun X Y => |f X Y|) :=
  (abs_average _ _).trans (avg_mono fun X _ => abs_average _ (f X))

theorem Bounded.integral (u : Bounded r w d) (hd : 0 ≤ d)
    (hf : JointAvg r (fun X Y => |f X Y|) ≤ a) :
    |JointAvg r (fun X Y => w X Y*f X Y)| ≤ d*a := by
  refine (abs_joint _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hf hd))
  rw [← JointAvg.scale]
  refine JointAvg.mono fun X hx Y hy => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (u X hx Y hy) (abs_nonneg _)

theorem product_l1 (ha : 0 < a) (hb : 0 < b)
    (hf : JointAvg r (fun X Y => f X Y^2) ≤ a^2)
    (hg : JointAvg r (fun X Y => g X Y^2) ≤ b^2) :
    JointAvg r (fun X Y => |f X Y*g X Y|) ≤ a*b := by
  have t : 2*a*b*JointAvg r (fun X Y => |f X Y*g X Y|) ≤
      b^2*JointAvg r (fun X Y => f X Y^2) + a^2*JointAvg r (fun X Y => g X Y^2) := by
    rw [← JointAvg.scale,← JointAvg.scale,← JointAvg.scale,← JointAvg.add]
    refine JointAvg.mono fun X _ Y _ => ?_
    have q := sq_nonneg (b*|f X Y|-a*|g X Y|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at q
    rw [abs_mul]
    linarith only [q]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*a*b by positivity)
  linarith only [t,mul_le_mul_of_nonneg_left hf (sq_nonneg b),
    mul_le_mul_of_nonneg_left hg (sq_nonneg a)]

theorem Bounded.product (u : Bounded r w d) (hd : 0 ≤ d)
    (ha : 0 < a) (hb : 0 < b)
    (hf : JointAvg r (fun X Y => f X Y^2) ≤ a^2)
    (hg : JointAvg r (fun X Y => g X Y^2) ≤ b^2) :
    |JointAvg r (fun X Y => w X Y*(f X Y*g X Y))| ≤ d*(a*b) :=
  u.integral hd (product_l1 ha hb hf hg)

variable {c : Fin n → ℝ} {C V : ℝ} {A : ℕ → ℝ}

def localMoment (r : ℕ) (w : Row n → Row n → ℝ) (tag : Tag) (c : Fin n → ℝ)
    (l : List ℕ) :=
  JointAvg r (fun X Y => w X Y*monomial c l (tag.choose X Y))

def pricedMoment (m r : ℕ) (G : Family n) (H : Row n → ℝ) (w : Row n → Row n → ℝ)
    (tag : Tag) (c : Fin n → ℝ) (l : List ℕ) (z : Charge) :=
  JointAvg r (fun X Y => w X Y*(z.value m r G H X*monomial c l (tag.choose X Y)))

def pairedMoment (m r : ℕ) (G : Family n) (H : Row n → ℝ) (w : Row n → Row n → ℝ)
    (z z' : Charge) :=
  JointAvg r (fun X Y => w X Y*(z.value m r G H X*z'.value m r G H X))

theorem Bounded.local_estimate (u : Bounded r w d) (hd : 0 ≤ d) (tag : Tag)
    (h : Limits r c C V) (q : Table C (5/4*V) A) (hn : r ≤ n)
    (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j) (le : l.sum ≤ 8) :
    |localMoment r w tag c l| ≤ d*A l.sum := by
  apply u.integral hd
  rw [tag.marginal hn (fun X => |monomial c l X|)]
  exact h.local_l1 q hn (by rcases tag.rank_cases r with a|a <;> omega) _ hl le

theorem Bounded.priced_estimate (u : Bounded r w d) (hd : 0 ≤ d) (tag : Tag)
    (p : Frame m r M T) (o : OnLine (m+1) r G H) (h : Limits r c C V) (q : Table C (5/4*V) A)
    (l : List ℕ) (hl : ∀ j ∈ l, 1 ≤ j) (le : l.sum ≤ 4) (z : Charge)
    (hb : 0 < b) (bb : A (2*l.sum) ≤ b^2) :
    |pricedMoment m r G H w tag c l z| ≤ d*(2*b) := by
  apply u.product hd (by norm_num) hb (z.l2 p o)
  rw [tag.marginal p.within.le (fun X => monomial c l X^2)]
  exact (h.local_l2 q p.within.le (by rcases tag.rank_cases r with a|a <;> omega) _ hl le).trans bb

theorem Bounded.paired_estimate (u : Bounded r w d) (hd : 0 ≤ d) (p : Frame m r M T)
    (o : OnLine (m+1) r G H) (z z' : Charge) :
    |pairedMoment m r G H w z z'| ≤ d*4 := by
  rw [show (4:ℝ)=2*2 by norm_num]
  exact u.product hd (by norm_num) (by norm_num) (z.l2 p o) (z'.l2 p o)

#print axioms product_l1
#print axioms Bounded.local_estimate
#print axioms Bounded.priced_estimate
#print axioms Bounded.paired_estimate
end Erdos1020.Slice.Traces.Moments
