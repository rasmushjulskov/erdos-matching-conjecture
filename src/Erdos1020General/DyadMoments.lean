import Erdos1020General.DyadTables

/-! Power means and signed coefficients in the logarithmic expansion. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice Slice.Parameters

namespace Make

variable {g : Grid} {t : Site g} {a b c D E : Ball} {z : ℝ} {m r : ℕ}

variable {f yp gy : ℕ → Ball}

theorem ok_moment (h : Known t yp (fun i => y^i) (n+1)) :
    Known t (retrieve (table (moment g yp) (n+1))) (faul y) (n+1) := by
  apply ok_table
  intro j hj b w
  have ht : Contains t
      (total (fun a => (mul g (yp (j-a)) (b a)).times (choose (j+1) a)) j)
      (∑ a ∈ range j, (j+1).choose a * y^(j-a)*faul y a) := by
    apply ok_total
    intro i hi
    dsimp only
    rw [ok_choose,mul_assoc]
    exact multiple ((h (j-i) (by omega)).product (w i hi)) _
  rw [moment,faul_eq]
  have v := divide ((ok_one t).sub ht) (j+1)
  rw [Nat.cast_add,Nat.cast_one] at v
  exact v

theorem ok_coeff (h : Known t f (faul y) (n+1)) (u : Known t gy (geo y) (n+1)) :
    Known t (coeff g f gy) (Parameters.coeff y) n := by
  intro j hj
  have v := (h (j+1) (by omega)).product (u (j+1) (by omega))
  have p := divide (v.times ((-1:ℤ)^(j+1+1))) (j+1)
  rw [Int.cast_pow,Int.cast_neg,Int.cast_one,Nat.cast_add,Nat.cast_one] at p
  rw [coeff,Parameters.coeff,mul_assoc,mul_comm ((-1:ℝ)^(j+1+1))]
  exact p

theorem ok_base (h : Known t yp (fun i => y^i) (n+1)) :
    Contains t (total (fun i => mul g (yp i) (reci (i+1))) (n+1))
      (∑ j ∈ range (n+1), y^j/((j:ℝ)+1)) := by
  apply ok_total
  intro j hj
  simpa only [Nat.cast_add,Nat.cast_one] using divide (h j hj) (j+1)

end Make

#print axioms Make.ok_moment
#print axioms Make.ok_coeff
#print axioms Make.ok_base
end Erdos1020.Dyad
