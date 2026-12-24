import Erdos1020General.OuterReport

/-! Interface between the two induction hypotheses and the subsequent finite sampling inequalities. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

structure Experiment (l n : ℕ) where
  D : Row l
  a : Fin n → ℝ
  S : Fin l → ℝ
  Z : Fin l → Row n → ℝ
  J : Row n → ℝ
  U : Fin l → Row n → ℝ
  B : Fin l → Row n → ℝ
  Y : ℝ

namespace Experiment

variable {l : ℕ}

def V (b : Experiment l n) (r : ℕ) := variance (r-1) b.a

def tail (b : Experiment l n) (m r : ℕ) (v : Report) :=
  unspent m r v.Q v.E (b.V r) (MS b.D b.S)

def norm (b : Experiment l n) (r : ℕ) := avg b.D (fun i => ip (r-1) (b.Z i) (b.Z i))
def derivative (b : Experiment l n) (r : ℕ) := avg b.D (fun i => cut (r-1) (b.Z i))

def OrderedAt (b : Experiment l n) (m r : ℕ) (v : Report) :=
  ∀ j, (0 ≤ b.a j → ∀ i ∈ b.D, b.a j-lambda m r ≤ b.S i) ∧
    b.a j ≤ inflation n r*(v.site m r+xParam m*v.bar)/(R r*v.Q)

def Accepted (b : Experiment l n) (i : Fin l) (X : Row n) :=
  0 ≤ lin b.a X + b.S i + b.Z i X

end Experiment

variable {l : ℕ}

structure Success (r : ℕ) (v : Report) (b : Experiment l n) : Prop where
  p : avg b.D (fun i => mean (r-1) (b.U i)) = v.p
  p' : avg b.D (fun i => mean (r-1-1) (b.B i)) = v.p'
  top : ∀ i ∈ b.D, Probability (r-1) (b.U i)
  lower : ∀ i ∈ b.D, Probability (r-1-1) (b.B i)
  test : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), b.U i X < 1 → b.Accepted i X
  link : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), 0 < b.J X → b.U i X = 0
  insert : ∀ i ∈ b.D, ∀ X ∈ space (r-1) (Fin n), ∀ Y ∈ layer (r-1-1) X, b.B i Y < 1 → b.U i X = 0

structure Observed (m r : ℕ) (v : Report) (b : Experiment l n) : Prop where
  shape : Shape n m r
  pos : 0 < v.Q
  ne : b.D.Nonempty
  zero : ∑ j, b.a j = 0
  center : avg b.D b.S = 0
  order : b.OrderedAt m r v
  success : Success r v b
  range : Probability (r-1) b.J
  parent_mean : mean (r-1) b.J = v.u
  corr : ip (r-1) b.J (lin b.a) = R r*b.Y
  net : 0 ≤ b.tail m r v
  norm : b.norm r ≤ v.shiftCost^2+factorCost m r v.Q (b.tail m r v)
  derivative : b.derivative r ≤ 2*factorCost m r v.Q (b.tail m r v)
  drift : avg b.D (fun i => mean (r-1) (b.Z i)) = v.shiftCost
  signal : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
    v.E-omegaR m r*v.Q^2*b.V r ≤ A^2 → v.u*(1-v.u) ≤ B^2 →
    omegaR m r*(v.Q-v.bar)*v.u ≤ R r*v.Q*b.Y+xParam m*v.unit m r+
      xParam m/omegaR m r*(A+xParam m*(xi m r/2))*B
  boost : ∀ {γ : ℝ}, 0 ≤ γ → γ*v.u ≤ b.Y → R r*v.w*γ^2 ≤ (1-v.w)*b.V r

def Finish : Prop :=
  ∀ {m r : ℕ} (v : Report), Budget m r v → 0 < v.Q ∧
    ∀ {l n : ℕ} (b : Experiment l n), Observed m r v b → False

def upperFail (e : Fin n ↪ Fin l) (g : Row l → ℝ) (i : Fin l) (X : Row n) :=
  1-g (insert i (X.map e))

def observe (m r : ℕ) (M T : Row l) (G : Family l) (H : Row l → ℝ)
    (e : Fin n ↪ Fin l) : Experiment l n :=
  let v := report m r M T G H
  let a := pull e (markMean m r M T G H)
  let F := fun i => pull e (atMark m r M T G H i)
  let g := pull e (ind G)
  ⟨M,labels r v.Q a,markValue m r v.Q a F,residualAt m r v.shiftCost v.Q a F,
    parents g,upperFail e (ind G),upperFail e H,ip r g (lin (labels r v.Q a))⟩

#print axioms Finish
#print axioms observe
end Erdos1020.Slice.Traces.Outer
