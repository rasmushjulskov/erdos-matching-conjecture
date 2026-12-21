import Erdos1020General.BitLaw

/-! Products of the three types of joint features. A lower success
forces upper acceptance. The same threshold bit occurs in both factors. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m k r : ℕ} {X Y : Row n} {G : Family n} {H : Row n → ℝ}

def plain (f : Row n → ℝ) : Feature n := fun X _ => f X
def hit (g : Row n → ℝ) : Feature n := fun _ y => bit y.2 * g y.1
def tested (m r : ℕ) (G : Family n) (f : Row n → ℝ) : Feature n :=
  fun X y => (upWeight m r * ind G X + lowWeight m r * bit y.2) * f X

theorem product_comm (r : ℕ) (H : Row n → ℝ) (f g : Feature n) :
    productMean r H f g = productMean r H g f := by
  unfold productMean
  simp only [mul_comm (f _ _)]

theorem plain_proj (H f : Row n → ℝ) (hx : X ∈ space r (Fin n)) :
    project r H (plain f) X = f X := by
  have v := flag_total H hx
  unfold project expect plain
  rw [← sum_mul,v,one_mul]

theorem hit_proj (r : ℕ) (H g : Row n → ℝ) :
    project r H (hit g) = nested (r-1) (fun Y => H Y * g Y) := by
  ext X
  rw [project_eq]
  simp [hit,toss,bit,nested]

theorem test_proj (m : ℕ) (G : Family n) (H f : Row n → ℝ) (hx : X ∈ space r (Fin n)) :
    project r H (tested m r G f) X = upperTest m r G H X * f X := by
  have he : (layer (r-1) X).Nonempty :=
    powersetCard_nonempty.mpr (by rw [(mem_powersetCard.mp hx).2]; omega)
  rw [project_eq,upperTest,blend,nested,add_mul,mul_right_comm (lowWeight _ _),
    mul_assoc (lowWeight _ _),← avg_mul_left,← avg_mul_left,
    ← avg_const he (upWeight m r*ind G X*f X),← avg_add]
  refine avg_congr fun Y _ => ?_
  simp only [tested,toss,bit,↓reduceIte,Bool.false_eq_true]
  ring

theorem product_plain (r : ℕ) (H f : Row n → ℝ) (g : Feature n) :
    productMean r H (plain f) g = ip r f (project r H g) := by
  refine avg_congr fun X _ => ?_
  simp only [plain,project,expect,mul_left_comm _ (f X),← mul_sum]

theorem product_hit (hn : r ≤ n) (H f g : Row n → ℝ) :
    productMean r H (hit f) (hit g) = mean (r-1) (fun Y => H Y * (f Y * g Y)) := by
  rw [product_eq,← JointAvg.lower hn]
  exact JointAvg.congr fun X _ Y _ => by simp [hit,bit,toss]

theorem product_both (o : Pair (m+1) r G H) (hr : 1 ≤ r) (f g : Row n → ℝ) :
    productMean r H (tested m r G f) (hit g) =
      JointAvg r (fun X Y => H Y * (f X * g Y)) := by
  rw [product_eq]
  refine JointAvg.congr fun X hx Y hy => ?_
  have h := flag_le o hr hx hy
  by_cases a : X ∈ G
  · simp [toss,hit,bit,tested,ind,a,weight_sum]
  have z : H Y = 0 := le_antisymm (by simpa [ind,a] using h) (o.range Y).1
  simp [toss,hit,bit,z]

theorem product_test (o : Pair (m+1) r G H) (hr : 1 ≤ r) (f g : Row n → ℝ) :
    productMean r H (tested m r G f) (tested m r G g) =
      JointAvg r (fun X Y => (H Y + (upWeight m r)^2 * (ind G X - H Y)) * (f X * g X)) := by
  rw [product_eq]
  refine JointAvg.congr fun X hx Y hy => ?_
  have h := flag_le o hr hx hy
  by_cases a : X ∈ G
  · simp [toss,tested,bit,ind,a,weight_sum]
    ring
  have z : H Y = 0 := le_antisymm (by simpa [ind,a] using h) (o.range Y).1
  simp [toss,tested,bit,z,ind,a]

theorem product_restore (o : Pair (m+1) r G H) (hr : 1 ≤ r) (hn : r ≤ n)
    {ι : Type*} [DecidableEq ι] (g : Row n → ℝ) (c : Fin n → ℝ) (d : ι → ℕ) (p : Finset ι) :
    productMean r H (tested m r G (powers c d p)) (hit g) =
      mean (r-1) (fun Y => H Y * g Y * restore univ (r-1) c d p (fun _ => 0) Y) := by
  rw [product_both o hr,← lifted_full hr hn (fun Y => H Y * g Y)]
  exact JointAvg.congr fun _ _ _ _ => by ring

#print axioms plain_proj
#print axioms hit_proj
#print axioms test_proj
#print axioms product_plain
#print axioms product_hit
#print axioms product_both
#print axioms product_test
#print axioms product_restore
end Erdos1020.Slice.Traces
