import Erdos1020General.RuleJoint

/-! The base covariance and first harmonic, including the inflated lower-row variance. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def liftVar :=
  (1-1/(r:ℝ))*(1-xParam m*(1/(r:ℝ)))*v.h*(1-v.h)

def baseC : Array2 2 :=
  ![![v.g*(1-v.g),v.h*(1-v.g)],![v.h*(1-v.g),v.liftVar]]

def crossTerm :=
  (lowWeight (m+1) r * v.raw .w [1] - lowWeight m r * v.get .h1)/upWeight m r

def topTerm :=
  (lowWeight (m+1) r^2*v.energy - 2*upWeight m r*lowWeight m r*v.crossTerm -
    lowWeight m r^2*v.get .h1)/upWeight m r^2

def baseL : Array2 2 :=
  ![![v.topTerm,v.crossTerm],![v.crossTerm,v.get .h1]]

def baseR (i j : Fin 2) := v.baseC i j - v.baseL i j

def totalEnergy :=
  upWeight m r^2*(v.g*(1-v.g)) + 2*upWeight m r*lowWeight m r*(v.h*(1-v.g)) +
    lowWeight m r^2*v.liftVar - lowWeight (m+1) r^2*v.energy

def firstEnergy :=
  lowWeight (m+1) r^2*v.energy - 3/400*xParam m - 11/100*v.e

def baseScalars := [v.totalEnergy,v.crossTerm,v.firstEnergy]
def cliqueScalar := v.h - 33/125

end Book

theorem read_h1 (u : Setup n m r) :
    u.book.get .h1 = linearGram r (nested (r-1) u.H) (nested (r-1) u.H) := rfl

theorem read_linear (u : Setup n m r) :
    u.book.raw .w [1] = ip r (nested (r-1) u.H) (lin u.c) := by
  rw [row_mean]
  refine avg_congr fun X _ => ?_
  rw [Setup.row,mono_single]
  simp only [power,lin,pow_one]

theorem read_cross (u : Setup n m r) (p : Frame m r u.M u.T) :
    u.book.crossTerm = linearGram r (ind u.G) (nested (r-1) u.H) := by
  rw [Book.crossTerm,read_linear,read_h1]
  exact (p.base_cross _ _).symm

theorem read_top (u : Setup n m r) (p : Frame m r u.M u.T) :
    u.book.topTerm = linearGram r (ind u.G) (ind u.G) := by
  rw [Book.topTerm,read_cross u p,read_h1,read_energy]
  exact (p.base_top _ _).symm

theorem Admissible.baseL (h : Admissible u z) : u.book.baseL =
    fun i j => linearGram r (active r u.G u.H i) (active r u.G u.H j) := by
  rw [Book.baseL,read_cross _ h.frame,read_top _ h.frame,read_h1]
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact comm _ _ _

theorem Admissible.liftVar (h : Admissible u z) :
    u.book.liftVar = liftedVar m r u.H := by rw [Book.liftVar,h.read_h,liftedVar]

theorem Admissible.baseC (h : Admissible u z) : u.book.baseC = fun i j =>
    if i = 1 ∧ j = 1 then liftedVar m r u.H else cov r (active r u.G u.H i) (active r u.G u.H j) := by
  rw [Book.baseC,h.read_g,h.read_h,h.liftVar,← cov_self,← h.frame.cov_base h.line.toPair]
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | skip
  change cov r (ind u.G) (nested (r-1) u.H) = cov r (nested (r-1) u.H) (ind u.G)
  rw [cov,cov,mul_comm,ip,ip,comm]

theorem Admissible.baseR (h : Admissible u z) :
    u.book.baseR = newVar r (active r u.G u.H) 1 (liftedVar m r u.H) := by
  ext i j
  rw [Book.baseR,h.baseC,h.baseL,newVar]

theorem Admissible.totalEnergy (h : Admissible u z) : 0 ≤ u.book.totalEnergy := by
  rw [Book.totalEnergy,h.read_g,h.read_h,h.liftVar,read_energy]
  exact sub_nonneg.mpr (h.frame.base_energy h.line.toPair)

theorem Admissible.estimates (h : Admissible u z) :
    0 ≤ u.book.firstEnergy ∧ 0 ≤ u.book.cliqueScalar := by
  rw [Book.firstEnergy,Book.cliqueScalar,read_energy,read_e,h.read_h]
  change 0 ≤ lowWeight (m+1) r^2 * Slice.energy m r u.G u.H -
      3/400*xParam m - 11/100*excess r u.G u.H ∧ _
  have hr := h.frame.hr
  have hn := h.frame.ground
  rcases h.frame.hm.eq_or_lt with e|e
  · subst m
    obtain ⟨_,_,a,_,_,b⟩ := Ordered.density_energy h.loss hr hn
    norm_num [xParam]
    constructor <;> linarith only [a,b]
  exact ⟨by linarith only [h.loss.coarse e hr hn h.previous.rows],
    sub_nonneg.mpr (h.loss.clique_gap e hr hn h.previous.rows).1.le⟩

theorem Admissible.baseScalars (h : Admissible u z) : ∀ a ∈ u.book.baseScalars, 0 ≤ a := by
  have hr := h.frame.hr
  simp only [Book.baseScalars,List.forall_mem_cons,List.not_mem_nil,false_implies]
  rw [read_cross _ h.frame]
  exact ⟨h.totalEnergy,h.line.toPair.cross (by omega) h.frame.within,h.estimates.1,
    fun _ => trivial⟩

#print axioms Admissible.baseL
#print axioms Admissible.baseR
#print axioms Admissible.estimates
#print axioms Admissible.baseScalars
end Erdos1020.Slice.Traces.Moments
