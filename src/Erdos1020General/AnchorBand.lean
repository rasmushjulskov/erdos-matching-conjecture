import Erdos1020General.AnchorFields

/-! Spectral tests after adjoining the two count indicators.
Only the lifted variance on the lower layer is increased. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice
variable {ι : Type*} [Fintype ι] {n m r : ℕ}

theorem first_gram (r : ℕ) (f : ι → Row n → ℝ) :
    Positive (fun i j => linearGram r (f i) (f j)) := by
  intro a
  unfold linearGram ip
  rw [form_dot (space r (Fin n)) a a (fun i => linPart r (f i)) (fun i => linPart r (f i))]
  exact nonneg _ _

theorem form_affine (a : ι → ℝ) (M N : ι → ι → ℝ) (b : ℝ) :
    form a a (fun i j => M i j + b*N i j) = form a a M + b*form a a N := by
  simp only [form,mul_add,sum_add_distrib,mul_left_comm (a _) b _,← mul_sum]

theorem MatrixBand.two {l h : ℝ} {M N P : ι → ι → ℝ}
    (t : MatrixBand l h M N P) :
    Positive (fun i j => N i j + l * M i j) ∧
    Positive (fun i j => h * M i j - N i j) := by
  constructor
  · intro a
    rw [form_affine]
    linarith only [(t.1 a).1]
  · intro a
    have e : (fun i j => h * M i j - N i j) = fun i j => -N i j + h*M i j := by
      ext i j
      ring
    rw [e,form_affine]
    simp only [form,mul_neg,sum_neg_distrib]
    have u := (t.1 a).2.1
    unfold form at u
    linarith only [u]

def newVar [DecidableEq ι] (r : ℕ) (F : ι → Row n → ℝ) (k : ι) (V : ℝ) (i j : ι) :=
  (if i = k ∧ j = k then V else cov r (F i) (F j)) - linearGram r (F i) (F j)

theorem one_larger [DecidableEq ι] (hr : 3 ≤ r) (hn : 2*r ≤ n) (F : ι → Row n → ℝ)
    (k : ι) {V : ℝ} (hv : cov r (F k) (F k) ≤ V) :
    MatrixBand (lo r (n-r)) (hi r (n-r)) (newVar r F k V) (W r F) (Z r F) := by
  have room : 2*r ≤ Fintype.card (Fin n) := by simpa
  suffices q : ∀ a, form a a (R r F) ≤ form a a (newVar r F k V) by
    simpa only [Fintype.card_fin] using four_tests hr room F _ q
  apply (Positive.sub_iff _ _).mp
  let u := fun i => if i = k then (1:ℝ) else 0
  have e : (fun i j => newVar r F k V i j - R r F i j) =
      fun i j => (V-cov r (F k) (F k))*(u i*u j) := by
    ext i j
    by_cases x : i = k <;> by_cases y : j = k <;> simp [newVar,R,u,x,y]
  rw [e]
  exact (Positive.outer u).smul (sub_nonneg.mpr hv)

namespace Traces
variable {M T : Row n} {G : Family n} {H : Row n → ℝ}

def liftedVar (m r : ℕ) (H : Row n → ℝ) :=
  (1-1/(r:ℝ))*(1-xParam m*(1/(r:ℝ)))*mean (r-1) H*(1-mean (r-1) H)

theorem Frame.lift_bound (p : Frame m r M T) (h : Pair (m+1) r G H) :
    cov r (nested (r-1) H) (nested (r-1) H) ≤ liftedVar m r H := by
  have hr := p.hr
  have a := h.lift_square p.within.le
  rw [lift_eq p.hm (by omega) p.ground] at a
  rw [cov,lower_identity p.within.le,liftedVar]
  linarith only [a]

def counted (M : Row n) (r : ℕ) (G : Family n) (H : Row n → ℝ) : Fin 4 → Row n → ℝ :=
  ![ind G,nested (r-1) H,mask M 0,mask M 1]

theorem Frame.anchor_band (p : Frame m r M T) (h : Pair (m+1) r G H) :
    let F := counted M r G H
    MatrixBand (lo r (n-r)) (hi r (n-r)) (newVar r F 1 (liftedVar m r H)) (W r F) (Z r F) := by
  have room : 2*r ≤ n := p.room.trans (by simpa using card_le_univ T)
  exact one_larger p.hr room (counted M r G H) 1 (p.lift_bound h)

theorem count_linear (M : Row n) (r : ℕ) (G : Family n) (H : Row n → ℝ) :
    let F : Fin 3 → Row n → ℝ := ![number M,ind G,nested (r-1) H]
    Positive (fun i j => linearGram r (F i) (F j)) := first_gram _ _

#print axioms first_gram
#print axioms MatrixBand.two
#print axioms one_larger
#print axioms Frame.anchor_band
#print axioms count_linear
end Traces
end Erdos1020.Slice
