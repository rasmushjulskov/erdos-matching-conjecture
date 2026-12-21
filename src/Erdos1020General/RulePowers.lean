import Erdos1020General.RuleSpectrum

/-! Population powers, including both normalizations of the interval matrices. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

variable {d : ℕ}

def Book.ceiling (v : Book n m r) :=
  inflation n r * (1-v.mu) / lowWeight (m+1) r

def Book.ceilingSharp (v : Book n m r) :=
  v.ceiling - inflation n r * lowWeight m r * (1/(r:ℝ)) * (1-v.h) * siteScale n r /
    lowWeight (m+1) r

def Book.bottom (v : Book n m r) :=
  -(inflation n r * (v.mu-(upWeight m r+lowWeight m r*(1/(r:ℝ)))*v.h*siteScale n r) /
    lowWeight (m+1) r)

theorem Admissible.ceilingSharp (h : Admissible u z) :
    u.book.ceilingSharp = pointCap m r u.G u.H := by
  rw [Book.ceilingSharp,Book.ceiling,h.read_mu,h.read_h,pointCap]

theorem Admissible.pointBounds (h : Admissible u z) (i : Fin n) :
    u.book.bottom ≤ u.c i ∧ u.c i ≤ u.book.ceilingSharp ∧
      u.book.ceilingSharp ≤ u.book.ceiling := by
  have hr := h.frame.hr
  have hm := h.frame.hm
  have p := h.line.toPair.point_caps hm (by omega) h.frame.ground i
  rw [Book.bottom,Book.ceilingSharp,Book.ceiling,h.read_mu,h.read_h]
  refine ⟨p.1,p.2,sub_le_self _ ?_⟩
  have f := inflation_pos (by omega : 1 ≤ r) h.frame.within
  have b := low_pos hm (by omega : 2 ≤ r)
  have w := low_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have q : 0 ≤ 1 - mean (r-1) u.H :=
    sub_nonneg.mpr (avg_range fun Y _ => h.line.range Y).2
  have a : 0 ≤ siteScale n r := div_nonneg (Nat.cast_nonneg _) (extensions_pos h.frame.within.le).le
  positivity

def labelSheet (P : ℕ → ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => P (f i+f j)⟩

def intervalSheet (P : ℕ → ℝ) (a b : ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => (b+a)*P (f i+f j+1) - P (f i+f j+2) - b*a*P (f i+f j)⟩

def minorSheet (P : ℕ → ℝ) (f : Fin d → ℕ) : Sheet :=
  ⟨d,fun i j => P 2*P (f i+f j) - P (f i+1)*P (f j+1)⟩

def Sheet.times (a : Sheet) (x : ℝ) : Sheet := ⟨a.dim,fun i j => x*a.cell i j⟩

theorem Sheet.holds.times {a : Sheet} (h : a.holds) {x : ℝ} (hx : 0 ≤ x) :
    (a.times x).holds := Positive.smul h hx

theorem Admissible.powers (h : Admissible u z) (f : Fin d → ℕ) :
    (labelSheet u.book.S f).holds ∧
    (intervalSheet u.book.S u.book.bottom u.book.ceiling f).holds ∧
    (minorSheet u.book.S f).holds := by
  have p := h.frame.kap_pos.le
  exact ⟨pow_gram p univ u.c f,pow_interval (S := univ) (c := u.c) p
    (fun i _ => (h.pointBounds i).1)
    (fun i _ => (h.pointBounds i).2.1.trans (h.pointBounds i).2.2) f,
    pow_cov _ univ u.c f⟩

def Book.powerTests (v : Book n m r) : List Sheet :=
  [labelSheet v.S ![1,2,3,4],intervalSheet v.S v.bottom v.ceiling ![1,2,3],
   (labelSheet v.S ![0,1,2,3]).times (1/(r:ℝ)),
   (intervalSheet v.S v.bottom v.ceiling ![0,1,2]).times (1/(r:ℝ)),
   minorSheet v.S ![2,3]]

theorem Admissible.powerTests (h : Admissible u z) : ∀ a ∈ u.book.powerTests, a.holds := by
  have e : 0 ≤ 1/(r:ℝ) := by positivity
  simp only [Book.powerTests,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨(h.powers ![1,2,3,4]).1,(h.powers ![1,2,3]).2.1,
    (h.powers ![0,1,2,3]).1.times e,(h.powers ![0,1,2]).2.1.times e,
    (h.powers ![2,3]).2.2,fun _ => trivial⟩

#print axioms Admissible.pointBounds
#print axioms Admissible.powers
#print axioms Admissible.powerTests
end Erdos1020.Slice.Traces.Moments
