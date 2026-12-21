import Erdos1020General.TailField

/-! Marginals and first and second moments of the deleted label. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {n r : ℕ} {c : Fin n → ℝ}
variable {f g : Row n → Row n → ℝ}

def diff (c : Fin n → ℝ) (X Y : Row n) := lin c X - lin c Y
def reduced (c : Fin n → ℝ) (x : ℝ) (X Y : Row n) := lin c X - x*diff c X Y

theorem JointAvg.mono (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, f X Y ≤ g X Y) :
    JointAvg r f ≤ JointAvg r g :=
  avg_mono fun X hx => avg_mono fun Y hy => h X hx Y hy

theorem JointAvg.congr (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, f X Y = g X Y) :
    JointAvg r f = JointAvg r g :=
  avg_congr fun X hx => avg_congr fun Y hy => h X hx Y hy

theorem JointAvg.add (r : ℕ) (f g : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => f X Y + g X Y) = JointAvg r f + JointAvg r g := by
  simp only [JointAvg,avg_add]

theorem JointAvg.sub (r : ℕ) (f g : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => f X Y - g X Y) = JointAvg r f - JointAvg r g := by
  simp only [JointAvg,avg_sub]

theorem JointAvg.scale (r : ℕ) (z : ℝ) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => z * f X Y) = z * JointAvg r f := by
  simp only [JointAvg,avg_mul_left]

theorem JointAvg.upper (r : ℕ) (f : Row n → ℝ) : JointAvg r (fun X _ => f X) = mean r f := by
  refine avg_congr fun X hx => avg_const (powersetCard_nonempty.mpr ?_) _
  rw [(mem_powersetCard.mp hx).2]
  exact Nat.sub_le _ _

theorem JointAvg.lower (hn : r ≤ n) (f : Row n → ℝ) :
    JointAvg r (fun _ Y => f Y) = mean (r-1) f := lower_identity hn f

theorem diff_erase (c : Fin n → ℝ) {X : Row n} {i : Fin n} (hi : i ∈ X) :
    diff c X (X.erase i) = c i := by
  rw [diff,lin,lin,sum_erase_eq_sub hi]
  ring

theorem JointAvg.deleted (hr : 1 ≤ r) (hn : r ≤ n) (f : ℝ → ℝ) (c : Fin n → ℝ) :
    JointAvg r (fun X Y => f (diff c X Y)) = (1/(n:ℝ)) * ∑ i, f (c i) := by
  have pos : (0:ℝ) < r := by positivity
  have e : JointAvg r (fun X Y => f (diff c X Y)) =
      (1/(r:ℝ)) * mean r (lin (fun i => f (c i))) := by
    unfold mean
    rw [← avg_mul_left]
    refine avg_congr fun X hx => ?_
    rw [delete_avg hr (mem_powersetCard.mp hx).2,lin,mul_comm (1/(r:ℝ)),← div_eq_mul_one_div]
    congr 1
    exact sum_congr rfl fun i hi => congrArg f (diff_erase c hi)
  rw [e,linear_mean hn,lin]
  field_simp

theorem inflation_pos (hr : 1 ≤ r) (hn : r < n) : 0 < inflation n r := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact div_pos (by linarith) (by linarith)

theorem inflate_kap (hr : 1 ≤ r) (hn : r < n) :
    inflation n r * kap n r = (r:ℝ)/n := by
  have a : (r:ℝ) < n := by exact_mod_cast hn
  have b : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h : 0 < (n:ℝ)-1 := by linarith
  have h' : 0 < (n:ℝ)-r := by linarith
  unfold inflation kap
  field_simp

theorem deleted_square (hr : 1 ≤ r) (hn : r < n) (c : Fin n → ℝ) :
    JointAvg r (fun X Y => diff c X Y ^ 2) = 1/(r:ℝ) * inflation n r * variance r c := by
  rw [JointAvg.deleted hr hn.le (fun t => t^2),variance,← mul_assoc, mul_assoc (1/(r:ℝ)),
    inflate_kap hr hn]
  field_simp

#print axioms JointAvg.deleted
#print axioms deleted_square
end Erdos1020.Slice
