import Erdos1020General.RuleBins

/-! The covariance before projection must use the same threshold bit in both features. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Book.crossRow (v : Book n m r) (p q : List ℕ) :=
  Sampling.total (divide q) fun a => 1/(r:ℝ) * v.insertRaw (p++a.1) a.2.sum

theorem Admissible.crossRow (h : Admissible u z) (p q : List ℕ) :
    u.book.crossRow p q =
      JointAvg r (fun X Y => u.H Y * (monomial u.c q X * monomial u.c p Y)) := by
  have hr := h.frame.hr
  have a : 1/(r:ℝ)*r = 1 := by field_simp
  have b := joint_change u.c (by omega : 1 ≤ r) q 0
    (fun _ Y => u.H Y * monomial u.c p Y)
  simp only [pow_zero,mul_one,zero_add] at b
  rw [Book.crossRow,← show JointAvg r (fun X Y => u.H Y * monomial u.c p Y * monomial u.c q X) =
    JointAvg r (fun X Y => u.H Y * (monomial u.c q X * monomial u.c p Y)) from
    JointAvg.congr (fun _ _ _ _ => by ring),b]
  refine total_congr _ fun t _ => ?_
  rw [h.insert_raw,← mul_assoc,a,one_mul,Setup.slot]
  refine JointAvg.congr fun X _ Y _ => ?_
  simp only [Setup.factor,Bool.false_eq_true,↓reduceIte,mono_append]
  ring

def Book.product (v : Book n m r) (p q : List ℕ) : Mode → Mode → ℝ
  | .hit, .hit => v.raw .h (p++q)
  | .hit, _ => v.crossRow p q
  | _, .hit => v.crossRow q p
  | .tested, .tested => v.raw .w (p++q) + (upWeight m r)^2*v.raw .v (p++q)
  | .tested, .plain | .plain, .tested => v.raw .t (p++q)
  | .plain, .plain => v.raw .p (p++q)

def Setup.useFlag (u : Setup n m r) (a : Mode) (p : List ℕ) :=
  (a.toDirection (monomial u.c p)).onFlag m r u.G

theorem Admissible.product (h : Admissible u z) (p q : List ℕ) (a b : Mode) :
    u.book.product p q a b = productMean r u.H (u.useFlag a p) (u.useFlag b q) := by
  have hr : 1 ≤ r := by have := h.frame.hr; omega
  cases a <;> cases b <;>
    simp only [Book.product,Setup.useFlag,Mode.toDirection,Direction.onFlag]
  · rw [read_raw,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp only [Tag.value,Tag.choose,Tag.lower,plain,toss,Bool.false_eq_true,↓reduceIte,mono_append]
    ring
  · rw [read_raw,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp only [Tag.value,Tag.choose,Tag.lower,plain,toss,tested,bit,Score,Bool.false_eq_true,
      ↓reduceIte,mono_append]
    ring
  · rw [h.crossRow,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp [plain,toss,hit,bit]
  · rw [read_raw,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp only [Tag.value,Tag.choose,Tag.lower,plain,toss,tested,bit,Score,Bool.false_eq_true,
      ↓reduceIte,mono_append]
    ring
  · rw [read_raw,read_raw,← JointAvg.scale,← JointAvg.add,product_test h.line.toPair hr]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp only [Tag.value,Tag.choose,Tag.lower,Bool.false_eq_true,↓reduceIte,mono_append]
    ring
  · rw [h.crossRow,product_both h.line.toPair hr]
  · rw [h.crossRow,product_comm,product_eq]
    refine JointAvg.congr fun _ _ _ _ => ?_
    simp [plain,toss,hit,bit]
  · rw [h.crossRow,product_comm,product_both h.line.toPair hr]
  · rw [h_raw _ _ h.frame.within.le,product_hit h.frame.within.le]
    simp only [mono_append]

def Book.jointProduct (v : Book n m r) (i j : Fin 12) :=
  v.product (code i).2 (code j).2 (code i).1 (code j).1

theorem flag_code (u : Setup n m r) (i : Fin 12) :
    u.useFlag (code i).1 (code i).2 = jointFlags m r u.G u.H i := by
  rw [Setup.useFlag,code_eq]
  rfl

theorem Admissible.jointProduct (h : Admissible u z) (i j : Fin 12) :
    u.book.jointProduct i j =
      productMean r u.H (jointFlags m r u.G u.H i) (jointFlags m r u.G u.H j) := by
  rw [Book.jointProduct,h.product,flag_code,flag_code]

#print axioms Admissible.crossRow
#print axioms Admissible.product
#print axioms Admissible.jointProduct
end Erdos1020.Slice.Traces.Moments
