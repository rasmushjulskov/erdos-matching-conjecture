import Erdos1020General.RuleCover

/-! Degree-zero rescaling and the six matrices of pointwise costs. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def rescale (r : ℕ) (i : Fin 3) : ℝ := if i.val = 0 then 1/(r:ℝ) else 1

def siteSheet (r : ℕ) (P : ℕ → ℝ) : Sheet :=
  ⟨3,fun i j => rescale r i * rescale r j * P (i.val+j.val)⟩

def Supported (r : ℕ) (P : ℕ → ℝ) :=
  0 ≤ 1/(r:ℝ)*P 0 ∧ (siteSheet r P).holds

theorem site_supported (r : ℕ) {w c : Fin n → ℝ} (hw : ∀ i ∈ T, 0 ≤ w i) :
    Supported r (sitePower T c w) := by
  constructor
  · exact mul_nonneg (by positivity)
      (sum_nonneg fun i hi => mul_nonneg (by simp) (hw i hi))
  have g := label_gram hw (fun i x => rescale r i * c x ^ i.val)
  refine Eq.mp (congrArg Positive ?_) g
  ext i j
  simp only [siteSheet,labelGram,sitePower,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [pow_add]
  ring

theorem Admissible.exterior_support (h : Admissible u z) : Supported r u.book.exteriorPay := by
  rw [funext h.exteriorPay]
  exact site_supported _ fun _ hi => sub_nonneg.mpr (h.frame.off_charge h.line.toPair hi)

theorem Admissible.link_support (h : Admissible u z) (sharp : Bool) :
    Supported r (u.book.linkPay sharp) := by
  have hr := h.frame.hr
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [funext (h.sharpPay sharp)]
  exact site_supported _ fun _ hi => mul_nonneg h.frame.kap_pos.le (sub_nonneg.mpr
    (h.frame.site_counted h.line.toPair h.last h.previous.ranks hi sharp))

def Book.linkPanel (v : Book n m r) (z : Region) : Panel :=
  ⟨[v.linkCap true-v.cut,v.linkCap false-v.cut,
    1/(r:ℝ)*v.exteriorPay 0,1/(r:ℝ)*v.linkPay false 0,1/(r:ℝ)*v.linkPay true 0],
    [siteSheet r v.exteriorPay,siteSheet r (v.linkPay false),siteSheet r (v.linkPay true)] ++
      v.markDebitTests z⟩

theorem Admissible.linkPanel (h : Admissible u z) : (u.book.linkPanel z).holds := by
  have a := h.exterior_support
  have b := h.link_support false
  have c := h.link_support true
  simp only [Panel.holds,Book.linkPanel,List.forall_mem_append,List.forall_mem_cons,
    List.not_mem_nil,false_implies]
  exact ⟨⟨sub_nonneg.mpr (h.linkCap true _ h.next.mem),
    sub_nonneg.mpr (h.linkCap false _ h.next.mem),a.1,b.1,c.1,fun _ => trivial⟩,
    ⟨a.2,b.2,c.2,fun _ => trivial⟩,h.markDebitTests⟩

theorem linkFits (v : Book n m r) (z : Region) : (v.linkPanel z).fits 5 [3,3,3,2,2,2] :=
  ⟨rfl,rfl⟩

def linkRows (n m r : ℕ) (z : Region) (v : Book n m r) := (v.linkPanel z).rows []

#print axioms Admissible.linkPanel
#print axioms linkFits
end Erdos1020.Slice.Traces.Moments
