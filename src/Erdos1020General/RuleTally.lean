import Erdos1020General.RuleCount

/-! Disjoint averages of count indicators and the two underlying fields. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def countField (n m r : ℕ) (i j : Fin 2) :=
  if i = 0 ∧ j = 0 then
    failure (m+1) r * (diffRate n m r + (1-xParam m*(1/(r:ℝ)))*lowerFail m r)
  else if i = 1 ∧ j = 1 then lowerFail (m+1) r*diffRate n m r/(1-1/(r:ℝ))
  else lowerFail (m+1) r * diffRate n m r

def Book.fieldCross (v : Book n m r) (i j : Fin 2) :=
  let U := frequency m r i*(v.bin .p i.val 0 (.field .U [])-v.offset)
  let J := frequency m r i*v.bin .p i.val 0 (.field .J [])
  if j = 0 then (lowWeight (m+1) r*U-lowWeight m r*J)/upWeight m r else J

theorem Admissible.countField_eq (h : Admissible u z) (i j : Fin 2) :
    countField n m r i j = ip r (D r (mask u.M i.val)) (mask u.M j.val) := by
  have t := h.frame.hr
  fin_cases i <;> fin_cases j
  · exact h.frame.mask_D00.symm
  · exact h.frame.mask_D01.symm
  · rw [D_symmetric (by omega) h.frame.within]
    exact h.frame.mask_D01.symm
  exact h.frame.mask_D11.symm

theorem Admissible.mask_field (h : Admissible u z) (i : Fin 2) (b : Charge) :
    u.book.bin .p i.val 0 (.field b []) =
      block r i.val u.M (b.value m r u.G u.H) u.T := by
  rw [read_bin,← zone_fixed h.frame.order.disjoint h.frame.all
    (show i.val ≤ min r u.M.card by
      have a := h.frame.hr
      have c := h.frame.hm
      rw [h.frame.size]; omega)
    (show r ≤ u.T.card by have a := h.frame.room; omega),← JointAvg.upper]
  simp only [Tag.value,Tag.rank,Tag.choose,Tag.lower,Sample.expr,monomial,List.map_nil,
    List.prod_nil,pow_zero,mul_one,one_mul,Bool.false_eq_true,↓reduceIte]

theorem Admissible.fieldCross (h : Admissible u z) (i j : Fin 2) :
    u.book.fieldCross i j = ip r (D r (mask u.M i.val)) (active r u.G u.H j) := by
  have t := h.frame.hr
  rw [Book.fieldCross,h.frequency_eq,h.mask_field,h.mask_field,h.read_offset,
    D_symmetric (by omega) h.frame.within]
  fin_cases j
  · exact (h.frame.upper_field (by omega : i.val ≤ 1) u.G u.H).symm
  exact (h.frame.lower_field (by omega : i.val ≤ 1) u.H).symm

def fourByFour (a b c : Array2 2) : Array2 4 :=
  ![![a 0 0,a 0 1,b 0 0,b 1 0],![a 1 0,a 1 1,b 0 1,b 1 1],
    ![b 0 0,b 0 1,c 0 0,c 0 1],![b 1 0,b 1 1,c 1 0,c 1 1]]

def Book.anchorR (v : Book n m r) :=
  fourByFour v.baseR (fun i j => v.covCross i j - v.projCross i j)
    (fun i j => countCov m r i j - countFirst n m r i j)

def Book.anchorW (v : Book n m r) :=
  fourByFour v.baseW (fun i j => v.fieldCross i j - v.projCross i j)
    (fun i j => countField n m r i j - countFirst n m r i j)

theorem cov_swap (r : ℕ) (f g : Row n → ℝ) : cov r f g = cov r g f := by
  rw [cov,cov,mul_comm,ip,ip,comm]

theorem Admissible.anchorR (h : Admissible u z) :
    u.book.anchorR = newVar r (counted u.M r u.G u.H) 1 (liftedVar m r u.H) := by
  simp only [Book.anchorR,h.baseR,fourByFour,h.covCross,h.projCross,h.countCov_eq,h.countFirst_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | skip
  all_goals
    simp only [newVar]
    exact congrArg₂ (· - ·) (cov_swap _ _ _) (gram_flip _ _ _)

theorem Admissible.anchorW (h : Admissible u z) :
    u.book.anchorW = W r (counted u.M r u.G u.H) := by
  have t := h.frame.hr
  simp only [Book.anchorW,h.baseW,fourByFour,h.fieldCross,h.projCross,h.countField_eq,h.countFirst_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | skip
  all_goals
    exact congrArg₂ (· - ·) (D_symmetric (by omega : 2 ≤ r) h.frame.within _ _) (gram_flip _ _ _)

def Book.anchorPanel (v : Book n m r) : Panel :=
  ⟨[],v.countMatrix :: spectrum n r v.anchorR v.anchorW⟩

theorem Admissible.anchorPanel (h : Admissible u z) : u.book.anchorPanel.holds := by
  refine ⟨(fun _ ha => by cases ha),?_⟩
  rw [Book.anchorPanel,List.forall_mem_cons,h.anchorR,h.anchorW]
  exact ⟨h.countMatrix,spectrum_pos (MatrixBand.two (h.frame.anchor_band h.line.toPair))⟩

theorem anchorFits (v : Book n m r) : v.anchorPanel.fits 0 [3,4,4] := ⟨rfl,rfl⟩

def anchorRows (n m r : ℕ) (_z : Region) (v : Book n m r) := v.anchorPanel.rows []

#print axioms Admissible.fieldCross
#print axioms Admissible.anchorR
#print axioms Admissible.anchorW
#print axioms Admissible.anchorPanel
#print axioms anchorFits
end Erdos1020.Slice.Traces.Moments
