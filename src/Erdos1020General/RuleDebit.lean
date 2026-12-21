import Erdos1020General.RuleSum

/-! The weighted remainders on the marks and on their complement. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

namespace Book
variable (v : Book n m r)

def markDebit (j : ℕ) :=
  v.ceilingSharp*v.mark j-v.mark (j+1)-singleCharge m r (v.missed false j) (v.missed true j)

def volume (j : ℕ) := v.tail j / kap n r

def exteriorPay (j : ℕ) :=
  v.ceilingSharp*v.tail j-v.tail (j+1) -
    (offUnit m r * ((1-lowWeight m r*xParam m*(1/(r:ℝ)))*v.volume j -
      offGain m r (v.linked false false j) (v.linked true false j)) +
      singleCharge m r (v.occupied false true j) (v.occupied true true j))

end Book

theorem Admissible.volume (h : Admissible u z) (j : ℕ) :
    u.book.volume j = ∑ i ∈ u.T, u.c i^j := by
  rw [Book.volume,h.read_tail,powMass,mul_div_cancel_left₀ _ h.frame.kap_pos.ne']

theorem Admissible.markDebit (h : Admissible u z) (j : ℕ) :
    u.book.markDebit j = sitePower u.M u.c (markRest m r u.T u.G u.H) j := by
  rw [Book.markDebit,sitePower,h.frame.mark_moment u.G u.H (fun i => u.c i^j),h.ceilingSharp,
    h.read_missed,h.read_missed,read_mark,read_mark]
  simp only [level,Setup.layerFn,↓reduceIte,Bool.false_eq_true,powMass,lin,pow_succ]
  unfold Setup.c
  ring

theorem Admissible.exteriorPay (h : Admissible u z) (j : ℕ) :
    u.book.exteriorPay j = sitePower u.T u.c (exteriorRest m r u.M u.T u.G u.H) j := by
  rw [Book.exteriorPay,h.ceilingSharp,h.volume,h.read_tail,h.read_tail,h.link_sum,
    h.link_sum,h.hit_sum,h.hit_sum]
  simp only [level,Setup.linkedFn,Setup.layerFn,↓reduceIte,Bool.false_eq_true,
    sitePower,powMass,offGain,singleCharge,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold exteriorRest offCost offGain singleCharge Setup.c
  rw [pow_succ]
  ring

theorem site_gram {w c : Fin n → ℝ} {a b : ℝ} (hw : ∀ i ∈ M, 0 ≤ w i)
    (lo : ∀ i ∈ M, a ≤ c i) (hi : ∀ i ∈ M, c i ≤ b) (f : Fin 2 → ℕ) :
    (labelSheet (sitePower M c w) f).holds ∧ (upperSheet (sitePower M c w) b f).holds ∧
      (lowerSheet (sitePower M c w) a f).holds := by
  have t := label_gram hw (fun i x => c x ^ f i)
  have l := label_gram (S := M) (w := fun i => w i*(c i-a))
    (fun i k => mul_nonneg (hw i k) (sub_nonneg.mpr (lo _ k))) (fun i x => c x ^ f i)
  have g := label_gram (S := M) (w := fun i => w i*(b-c i))
    (fun i k => mul_nonneg (hw i k) (sub_nonneg.mpr (hi _ k))) (fun i x => c x ^ f i)
  refine ⟨Eq.mp (congrArg Positive ?_) t,Eq.mp (congrArg Positive ?_) g,Eq.mp (congrArg Positive ?_) l⟩
  all_goals
    ext i j
    simp only [labelGram,labelSheet,upperSheet,lowerSheet,sitePower,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [pow_add]
    ring

def Book.markDebitTests (v : Book n m r) (z : Region) :=
  [labelSheet v.markDebit ![0,1],upperSheet v.markDebit (topCap n m r z) ![0,1],
   lowerSheet v.markDebit v.sep ![0,1]]

theorem Admissible.markDebitTests (h : Admissible u z) :
    ∀ a ∈ u.book.markDebitTests z, a.holds := by
  have hm := h.frame.hm
  have s : ∀ i ∈ u.M, 0 ≤ markRest m r u.T u.G u.H i := by
    intro i hi
    rw [markRest,sub_nonneg,div_le_iff₀ (by positivity : 0 < (m:ℝ)),mul_right_comm]
    exact h.frame.mark_charge h.line.toPair hi
  obtain ⟨a,b,c⟩ := site_gram s h.separates.1.1 (fun i _ => (h.caps i).2) ![0,1]
  simp only [Book.markDebitTests,funext h.markDebit,List.forall_mem_cons,List.not_mem_nil,false_implies]
  exact ⟨a,b,c,fun _ => trivial⟩

#print axioms Admissible.markDebit
#print axioms Admissible.exteriorPay
#print axioms Admissible.markDebitTests
end Erdos1020.Slice.Traces.Moments
