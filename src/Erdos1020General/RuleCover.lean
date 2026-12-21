import Erdos1020General.RuleDebit

/-! Both link costs, before and after averaging over exterior labels. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def omitRate (m r : ℕ) (l : Bool) :=
  1-((level r l-1:ℕ):ℝ)/outSize m r

namespace Book
variable (v : Book n m r)

def cover (sharp : Bool) (w a b : ℝ) :=
  let u := (w*v.t0-a)/omitRate m r false
  let t := (w*v.t1-b)/omitRate m r true
  let p := (v.p0+omitRate m r false-1)/omitRate m r false
  let q := (v.p1+omitRate m r true-1)/omitRate m r true
  if sharp then sharpBill m (r-1) u t (w*p) (w*q)
  else coarseBill m (r-1) u t

def linkCap (sharp : Bool) :=
  v.ceilingSharp - eta n m r*(1-lowWeight m r*xParam m*(1/(r:ℝ))) +
    eta n m r*conversion m r*v.cover sharp 1 0 0

def linkPay (sharp : Bool) (j : ℕ) :=
  kap n r *
    (v.cover sharp (v.volume j) (v.occupied false true j) (v.occupied true true j) -
    ((1-lowerFail (m+1) (r-1))*v.linked false false j +
      lowerFail (m+1) (r-1)*v.linked true false j))

end Book

theorem Admissible.omitRate_eq (h : Admissible u z) (l : Bool) :
    omitRate m r l = omitProb (level r l) u.T := by
  rw [omitRate,h.out_size,omitProb]

theorem Admissible.linkCap (h : Admissible u z) (sharp : Bool) (i : Fin n) (hi : i ∈ u.T) :
    u.c i ≤ u.book.linkCap sharp := by
  have hr := h.frame.hr
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have e := h.frame.site_ceiling h.line.toPair h.last h.previous.ranks hi sharp
  rw [Book.linkCap,h.ceilingSharp]
  simp only [Book.cover,h.omitRate_eq,one_mul]
  exact e

theorem Admissible.sharpPay {t : ℕ} {u : Setup n m (t+1)}
    (h : Admissible u z) (sharp : Bool) (j : ℕ) :
    u.book.linkPay sharp j =
      sitePower u.T u.c (linkRest m t u.M u.T u.last u.G u.H sharp) j := by
  rw [Book.linkPay,Book.cover,h.omitRate_eq,h.omitRate_eq,h.volume,h.hit_sum,h.hit_sum,
    h.link_sum,h.link_sum]
  cases sharp <;>
    simp only [level,Setup.linkedFn,Setup.layerFn,↓reduceIte,Bool.false_eq_true,Nat.add_sub_cancel,
      sitePower,sharpBill,coarseBill,siteCharge,lineCost,
      mul_sum,sum_mul,sum_div,← sum_add_distrib,← sum_sub_distrib] <;>
    refine sum_congr rfl fun i _ => ?_
  all_goals
    simp only [linkRest,bills,siteGain,afterLast,afterCost,sharpBill,coarseBill,siteCharge,lineCost,
      ↓reduceIte,Bool.false_eq_true,Book.t0,Book.t1,Book.p0,Book.p1,Setup.book,Key.value,Nat.add_sub_cancel]
    ring

#print axioms Admissible.linkCap
#print axioms Admissible.sharpPay
end Erdos1020.Slice.Traces.Moments
