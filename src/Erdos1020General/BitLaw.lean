import Erdos1020General.BinLower

/-! Exact conditional law used in the joint spectral tests.
The threshold bit is shared by the factors of every product. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m k r : ℕ} {ι : Type*} [Fintype ι]
variable {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}

abbrev Flag (n : ℕ) := Row n × Bool
abbrev Feature (n : ℕ) := Row n → Flag n → ℝ

def bit (b : Bool) : ℝ := if b then 1 else 0
def toss (h : ℝ) (f : Bool → ℝ) := h * f true + (1-h) * f false

def flagLaw (r : ℕ) (H : Row n → ℝ) (X : Row n) (y : Flag n) : ℝ :=
  if y.1 ∈ layer (r-1) X then
    (if y.2 then H y.1 else 1-H y.1) / (layer (r-1) X).card
  else 0

def project (r : ℕ) (H : Row n → ℝ) (f : Feature n) (X : Row n) :=
  expect (flagLaw r H X) (f X)

def productMean (r : ℕ) (H : Row n → ℝ) (f g : Feature n) :=
  mean r (project r H (fun X y => f X y*g X y))

theorem project_eq (r : ℕ) (H : Row n → ℝ) (f : Feature n) (X : Row n) :
    project r H f X = avg (layer (r-1) X) (fun Y => toss (H Y) (fun b => f X (Y,b))) := by
  rw [project,expect,Fintype.sum_prod_type,avg,sum_div]
  let s := layer (r-1) X
  have e : s = univ.filter (· ∈ s) := by ext; simp
  calc
    _ = ∑ Y : Row n, if Y ∈ s then toss (H Y) (fun b => f X (Y,b)) / s.card else 0 := by
      refine sum_congr rfl fun Y _ => ?_
      rw [Fintype.sum_bool]
      by_cases hy : Y ∈ layer (r-1) X <;>
        simp [flagLaw,toss,s,hy,div_mul_eq_mul_div,add_div]
    _ = _ := by rw [← sum_filter,← e]

theorem flag_nn (o : Pair k r G H) (X : Row n) (y : Flag n) : 0 ≤ flagLaw r H X y := by
  rw [flagLaw]
  split
  · apply div_nonneg _ (Nat.cast_nonneg _)
    split
    · exact (o.range _).1
    exact sub_nonneg.mpr (o.range _).2
  exact le_rfl

theorem flag_total (H : Row n → ℝ) (hx : X ∈ space r (Fin n)) :
    ∑ y, flagLaw r H X y = 1 := by
  have ne := powersetCard_nonempty.mpr (show r-1 ≤ X.card by
    rw [(mem_powersetCard.mp hx).2]; omega)
  have e := project_eq r H (fun _ _ => 1) X
  simpa only [project,expect,mul_one,toss,add_sub_cancel,add_sub_cancel_left,
    avg_const ne] using e

theorem Frame.flag_band (p : Frame m r M T) (o : Pair (m+1) r G H) (F : ι → Feature n) :
    let f := fun i => project r H (F i)
    MatrixBand (lo r (n-r)) (hi r (n-r))
      (fun i j => productMean r H (F i) (F j) - mean r (f i)*mean r (f j) -
        linearGram r (f i) (f j)) (W r f) (Z r f) := by
  have a : 2*r ≤ Fintype.card (Fin n) := p.room.trans (by simpa using card_le_univ T)
  have h := joint p.hr a (flagLaw r H) F (fun X _ y => flag_nn o X y)
    (fun _ hx => flag_total H hx)
  rw [Joint,Fintype.card_fin] at h
  exact h

theorem product_eq (r : ℕ) (H : Row n → ℝ) (f g : Feature n) :
    productMean r H f g = JointAvg r
      (fun X Y => toss (H Y) (fun b => f X (Y,b)*g X (Y,b))) := by
  unfold productMean mean JointAvg
  exact avg_congr fun X _ => project_eq r H _ X

theorem mean_eq_bit (r : ℕ) (H : Row n → ℝ) (f : Feature n) :
    mean r (project r H f) =
      JointAvg r (fun X Y => toss (H Y) (fun b => f X (Y,b))) :=
  avg_congr fun X _ => project_eq r H f X

#print axioms project_eq
#print axioms flag_total
#print axioms Frame.flag_band
#print axioms product_eq
end Erdos1020.Slice.Traces
