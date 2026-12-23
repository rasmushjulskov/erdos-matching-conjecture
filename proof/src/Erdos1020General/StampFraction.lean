import Erdos1020General.StampPoly

/-! No polynomial division is used. To add fractions multiply only by the
missing factors of the two denominators. Each reciprocal checks its divisor. -/

namespace Erdos1020.Stamp
open Symbolic

noncomputable section

structure Ratio (w : Frame) where
  num : Poly w
  ds : List ℕ

namespace Ratio
variable {w : Frame} {s : Point}

def lit (w : Frame) (n : ℕ) : Ratio w := ⟨Poly.lit w n,[]⟩
def load (w : Frame) (a : Frac) : Ratio w := ⟨Poly.load w a.num,a.ds⟩
def eval (s : Point) (a : Ratio w) := a.num.value s / den s Gate.bank a.ds

def neg (a : Ratio w) : Ratio w := ⟨a.num.neg,a.ds⟩
def mul (a b : Ratio w) : Ratio w := ⟨a.num.mul b.num,a.ds++b.ds⟩
def add (a b : Ratio w) : Ratio w :=
  if a.ds = b.ds then ⟨a.num.add b.num,a.ds⟩ else
    let x := Frac.separate a.ds b.ds
    ⟨(a.num.factors x.1).add (b.num.factors x.2),a.ds++x.1⟩

def same (a b : Ratio w) : Bool := (a.add b.neg).num.vanishes
def vanishes (a : Ratio w) := a.num.vanishes

def candidates := (List.range 60).map (fun i => [i]) ++ [[52,59]]

def inverse (a : Ratio w) : Option (Ratio w) :=
  let matchAt := fun l => a.num.agrees ((Poly.lit w 1).factors l)
  (candidates.find? matchAt).map fun l => ⟨(Poly.lit w 1).factors a.ds,l⟩

@[simp] theorem eval_lit (s : Point) (w : Frame) (n : ℕ) :
    eval s (lit w n) = n := by simp [eval,lit,Poly.lit]

@[simp] theorem eval_load (s : Point) (w : Frame) (a : Frac) :
    eval s (load w a) = Frac.eval s Gate.bank a := by
  simp [eval,load,Poly.load_eq,Frac.eval]

theorem eval_neg (s : Point) (a : Ratio w) :
    eval s a.neg = -eval s a := by simp [eval,neg,Poly.neg,neg_div]

theorem eval_mul (s : Point) (a b : Ratio w) :
    eval s (a.mul b) = eval s a * eval s b := by
  simp only [eval,mul,Poly.mul,den_append,div_mul_div_comm]

theorem eval_add (h : Stable Gate.bank s) (a b : Ratio w) :
    eval s (a.add b) = eval s a + eval s b := by
  unfold add
  split
  · rename_i e; simp only [eval,Poly.add,add_div,e]
  simp only [eval,Poly.add,Poly.factors_eq,den_append,add_div]
  rw [mul_div_mul_right _ _ (h.nz _),Frac.separate_ok,
    mul_div_mul_right _ _ (h.nz _)]

theorem eval_zero {a : Ratio w} (e : a.vanishes = true) (s : Point) :
    eval s a = 0 := by rw [eval,Poly.vanishes_ok e,zero_div]

theorem eval_same {a b : Ratio w} (h : Stable Gate.bank s) (e : a.same b = true) :
    eval s a = eval s b := by
  have t := eval_zero (a := a.add b.neg) e s
  rw [eval_add h,eval_neg,← sub_eq_add_neg] at t
  exact sub_eq_zero.mp t

theorem eval_inverse {a b : Ratio w} (e : a.inverse = some b) (s : Point) :
    eval s b = (eval s a)⁻¹ := by
  obtain ⟨l,h,rfl⟩ := Option.map_eq_some_iff.mp e
  have ok := List.find?_some h
  have g := Poly.agrees_ok ok s
  simp only [eval,g,Poly.factors_eq,Poly.lit,Nat.cast_one,one_mul,inv_div]

end Ratio

end

#print axioms Ratio.eval_add
#print axioms Ratio.eval_inverse
#print axioms Ratio.eval_same
end Erdos1020.Stamp
