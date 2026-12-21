import Erdos1020General.SectionPrime

/-! Center the test and complete a square on the other layer. The
identity keeps the sign of the disjoint covariance explicit. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

variable {S : Row n} {t : ℕ}

def shift (f : Row n → ℝ) (p : ℝ) (X : Row n) := f X - p
def covGap (S : Row n) (t r : ℕ) (f g : Row n → ℝ) :=
  avg (layer t S) f * avg (layer r S) g - dot (layer t S) f (K r S g)

theorem fluctuation (ht : t ≤ S.card) (f : Row n → ℝ) :
    let p := avg (layer t S) f
    dot (layer t S) (shift f p) (shift f p) =
      (avg (layer t S) fun X => (f X)^2) - p^2 := by
  let p := avg (layer t S) f
  have e : (fun X => shift f p X * shift f p X) =
      fun X => (f X)^2 - 2*p * f X + p^2 := by
    funext X
    unfold shift
    ring
  dsimp only [dot]
  rw [e,avg_add,avg_sub,avg_mul_left,avg_const (powersetCard_nonempty.mpr ht)]
  unfold p
  ring

theorem vanishing (ht : t ≤ S.card) (f : Row n → ℝ) :
    Van S t 1 (shift f (avg (layer t S) f)) := by
  apply Van.centered
  unfold shift
  rw [avg_sub,avg_const (powersetCard_nonempty.mpr ht),sub_self]

theorem residual_dot (room : t+r ≤ S.card) (f g : Row n → ℝ) (q : ℝ) :
    let p := avg (layer t S) f
    dot (layer r S) (K t S (shift f p)) (shift g q) = -covGap S t r f g := by
  have ne : (layer t S).Nonempty := powersetCard_nonempty.mpr (by omega)
  dsimp only
  unfold dot shift K
  simp_rw [mul_sub]
  rw [avg_sub,avg_mul_right,avg_disj_marginal _ _ _ (by omega : r+t ≤ S.card),
    avg_sub,avg_const ne,sub_self,zero_mul,sub_zero]
  have e := dotK S t r (fun X => f X - avg (layer t S) f) g
  unfold dot K at e
  rw [e]
  simp_rw [mul_sub]
  rw [avg_sub,avg_mul_right,avg_disj_marginal _ _ _ room]
  unfold covGap dot K
  simp_rw [mul_comm _ (f _)]
  ring

theorem square_on (S : Row n) (r : ℕ) (f g : Row n → ℝ) (w : ℝ) :
    -2*w * dot (layer r S) f g ≤ dot (layer r S) f f + w^2 * dot (layer r S) g g := by
  unfold dot
  rw [← avg_mul_left,← avg_mul_left,← avg_add]
  exact avg_mono fun X _ => by linarith only [sq_nonneg (f X + w*g X)]

theorem square_gap (room : t+r ≤ S.card) (f g : Row n → ℝ) (w : ℝ) :
    let l := shift f (avg (layer t S) f)
    2*w * covGap S t r f g ≤ dot (layer r S) (K t S l) (K t S l) +
      w^2 * ((avg (layer r S) fun X => (g X)^2) - (avg (layer r S) g)^2) := by
  have e := square_on S r (K t S (shift f (avg (layer t S) f)))
    (shift g (avg (layer r S) g)) w
  rw [residual_dot room,fluctuation (by omega : r ≤ S.card)] at e
  dsimp only
  linarith only [e]

#print axioms fluctuation
#print axioms residual_dot
#print axioms square_gap
end Erdos1020.Slice.Ordered.Sections
