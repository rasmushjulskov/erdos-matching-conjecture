import Erdos1020General.BinMeasure

/-! State weights w,v,d on upper rows and h,q on lower rows. These
are the conditional means over the threshold bit. Power arguments
and the selected count use the same member of the pair. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m k r : ℕ} {ι : Type*} [Fintype ι]
variable {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}

inductive State where
  | w
  | v
  | d
  | h
  | q

def State.mass (a : State) (G : Family n) (H : Row n → ℝ) (X Y : Row n) :=
  match a with
  | .w | .h => H Y
  | .v => ind G X-H Y
  | .d => 1-ind G X
  | .q => 1-H Y

def State.select (a : State) (r : ℕ) (M T : Row n) (z : Zone) (X Y : Row n) :=
  match a with
  | .w | .v | .d => zoneWeight r M T z X
  | .h | .q => zoneWeight (r-1) M T z Y

def State.good (a : State) : Prop := a = .w ∨ a = .v

theorem flag_le (o : Pair k r G H) (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) : H Y ≤ ind G X := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have v := (mem_powersetCard.mp hx).2
  exact insert_le o sub (by omega)

theorem State.range (a : State) (o : Pair k r G H) (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) :
    0 ≤ a.mass G H X Y ∧ a.mass G H X Y ≤ 1 := by
  have h := o.range Y
  have g := ind_range G X
  have e := flag_le o hr hx hy
  cases a <;> simp only [mass] <;> constructor <;> linarith

theorem State.selected (a : State) (ha : a.good) (o : Pair k r G H) (hr : 1 ≤ r)
    (hx : X ∈ space r (Fin n)) (hy : Y ∈ layer (r-1) X) (pos : 0 < a.mass G H X Y) :
    X ∈ G := by
  by_contra v
  have e := flag_le o hr hx hy
  have h := (o.range Y).1
  rcases ha with rfl | rfl <;> simp only [mass,ind,ite_eq_right v] at e pos <;> linarith

theorem State.select_nn (a : State) (r : ℕ) (M T : Row n) (z : Zone) (X Y : Row n) :
    0 ≤ a.select r M T z X Y := by cases a <;> exact zone_nn _ _ _ _ _

def localGram (r : ℕ) (w : Row n → Row n → ℝ) (f : ι → Row n → Row n → ℝ) (i j : ι) :=
  JointAvg r (fun X Y => w X Y * (f i X Y * f j X Y))

theorem local_gram (r : ℕ) (w : Row n → Row n → ℝ)
    (hw : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, 0 ≤ w X Y)
    (f : ι → Row n → Row n → ℝ) : Positive (localGram r w f) :=
  Positive.avg (space r (Fin n))
    (fun X i j => avg (layer (r-1) X) (fun Y => w X Y * (f i X Y * f j X Y)))
    (fun X hx => positive_gram _ _ (fun i => f i X) (hw X hx))

theorem State.gram (a : State) (o : Pair k r G H) (hr : 1 ≤ r)
    (M T : Row n) (z : Zone) (f : ι → Row n → Row n → ℝ) :
    Positive (localGram r (fun X Y => a.select r M T z X Y * a.mass G H X Y) f) :=
  local_gram r _ (fun _ hx _ hy =>
    mul_nonneg (a.select_nn _ _ _ _ _ _) (a.range o hr hx hy).1) f

theorem State.priced (a : State) (ha : a.good) (o : Pair k r G H) (hr : 1 ≤ r)
    (M T : Row n) (z : Zone) (u : Row n → ℝ) (hu : ∀ X ∈ G, 0 ≤ u X)
    (f : ι → Row n → Row n → ℝ) :
    Positive (localGram r (fun X Y => a.select r M T z X Y * a.mass G H X Y * u X) f) := by
  refine local_gram r _ (fun X hx Y hy => ?_) f
  rcases (a.range o hr hx hy).1.eq_or_lt with v|v
  · rw [← v,mul_zero,zero_mul]
  exact mul_nonneg (mul_nonneg (a.select_nn _ _ _ _ _ _) v.le)
    (hu X (a.selected ha o hr hx hy v))

def topPrice (m r : ℕ) (H : Row n → ℝ) (X : Row n) :=
  1-lowerFail m r-mean (r-1) H+rate n r*secondField r H X

def topCap (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X : Row n) :=
  slack m r G H X * (upWeight m r-rate n r*lowWeight (m+1) r*slack m r G H X)

theorem Frame.prices (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (X : Row n) (hx : X ∈ G) :
    0 ≤ slack m r G H X ∧ 0 ≤ topPrice m r H X ∧ 0 ≤ topCap m r G H X := by
  have b := p.hr
  have h := o.localizes p.hm (by omega) p.ground ls X hx
  refine ⟨h.1,?_,mul_nonneg h.1 (sub_nonneg.mpr h.2.2)⟩
  rw [topPrice,lowerFail,secondField,mul_div_cancel₀ _ (rate_pos (by omega) p.within).ne']
  linarith only [h.2.1]

#print axioms State.range
#print axioms State.gram
#print axioms State.priced
#print axioms Frame.prices
end Erdos1020.Slice.Traces
