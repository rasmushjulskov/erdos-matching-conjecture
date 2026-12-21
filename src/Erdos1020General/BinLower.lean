import Erdos1020General.BinGrams

/-! The lower residual has the required sign after extension.
Count selection and the test functions here depend on the lower row. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {ι : Type*} [Fintype ι]
variable {M T : Row n} {G : Family n} {H : Row n → ℝ}

def lowerPrice (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack m r G H X - ((1-xParam m*(1/(r:ℝ)))*(upWeight m r-mean (r-1) H) +
    xParam m * secondField r H X)/lowWeight (m+1) r

theorem Frame.lower_formula (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (X : Row n) :
    lowerPrice m r G H X = slack m r G H X -
      1/(m:ℝ)/(rate n r * lowWeight (m+1) r) *
        (upWeight m r - mean (r-1) H + rate n r * secondField r H X) := by
  have hr := p.hr
  have hm := p.hm
  have a := rate_pos (by omega : 2 ≤ r) p.within
  have b := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [lowerPrice,xParam,← inverse_rate p.hm (by omega) p.ground]
  field_simp

theorem Frame.lower_average (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (Y : Row n) : 0 ≤ H Y * extend Y (lowerPrice m r G H) := by
  rcases (o.range Y).1.eq_or_lt with hz|hz
  · rw [← hz,zero_mul]
  have hr := p.hr
  have t := o.lower_localizes p.hm (by omega) p.ground ls Y hz
  have u := (o.off_size_lower p.hm (by omega) p.ground hz).2
  have v := powersetCard_nonempty.mpr (show 1 ≤ Yᶜ.card by omega)
  apply mul_nonneg hz.le
  unfold extend
  simp_rw [p.lower_formula,avg_sub,avg_mul_left,avg_add,avg_const v,avg_mul_left]
  exact sub_nonneg.mpr t

theorem Frame.lower_gram (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (z : Zone) (f : ι → Row n → ℝ) :
    Positive (localGram r (fun X Y => zoneWeight (r-1) M T z Y * H Y * lowerPrice m r G H X)
      (fun i _ Y => f i Y)) := by
  have hr := p.hr
  have e : localGram r (fun X Y => zoneWeight (r-1) M T z Y * H Y * lowerPrice m r G H X)
      (fun i _ Y => f i Y) = fun i j =>
        avg (space (r-1) (Fin n)) (fun Y =>
          (zoneWeight (r-1) M T z Y * (H Y * extend Y (lowerPrice m r G H))) * (f i Y * f j Y)) := by
    ext i j
    rw [localGram,couples (by omega : 1 ≤ r) p.within.le]
    simp only [extend,avg_mul_right,avg_mul_left,mul_assoc]
  rw [e]
  exact positive_gram _ _ f (fun Y _ => mul_nonneg (zone_nn _ _ _ _ _) (p.lower_average o ls Y))

theorem Frame.upper_grams (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (a : State) (ha : a.good) (z : Zone) (f : ι → Row n → Row n → ℝ) :
    let w := fun X Y => a.select r M T z X Y * a.mass G H X Y
    Positive (localGram r (fun X Y => w X Y * slack m r G H X) f) ∧
    Positive (localGram r (fun X Y => w X Y * topPrice m r H X) f) ∧
    Positive (localGram r (fun X Y => w X Y * topCap m r G H X) f) := by
  have hr := p.hr
  have t := a.priced ha o (by omega : 1 ≤ r) M T z (ι := ι)
  exact ⟨t _ (fun X h => (p.prices o ls X h).1) f,
    t _ (fun X h => (p.prices o ls X h).2.1) f,
    t _ (fun X h => (p.prices o ls X h).2.2) f⟩

#print axioms Frame.lower_formula
#print axioms Frame.lower_average
#print axioms Frame.lower_gram
#print axioms Frame.upper_grams
end Erdos1020.Slice.Traces
