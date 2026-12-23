import Erdos1020General.NodeTerms

/-! Upper bounds for the finite price and its repeated differences at zero, using natural numbers rounded up at every step. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Table

def Q : ℕ := 10^12
def up (a b : ℕ) := (a+b-1)/b

theorem Q_pos : 0 < Q := by norm_num [Q]
theorem Qr : (0:ℝ) < Q := by exact_mod_cast Q_pos

theorem up_ok {a b : ℕ} (h : 0 < b) : (a:ℝ)/b ≤ up a b := by
  rw [div_le_iff₀ (by exact_mod_cast h)]
  have t : a ≤ up a b*b := by
    have := Nat.lt_div_mul_add (a := a+b-1) h
    unfold up
    omega
  exact_mod_cast t

/-! Bounds, scaled by `Q`, for the ratio of the nodes, their product, the ratio of the price at zero and the two smallest denominators. -/
structure Input where
  Y : ℕ
  j : ℕ
  u : ℕ
  t : ℕ
  C : ℕ

namespace Input
variable (a : Input)

def zero (y i : ℕ) := up (Q*(Q+i*y)) (Q+(i+1)*y+(i+1)*a.u)
def far (y i : ℕ) := up (Q*(Q+i*y)) (Q+(i+1)*y+(i+2)*a.u)
def left (i : ℕ) := up (Q*(Q+i*a.j)) (Q+i*a.j+(i+1)*a.u)
def right (i : ℕ) := max (a.far a.Y i) (a.far a.j i)
def origin (i : ℕ) := max (a.zero a.Y i) (a.zero a.j i)
def rightI (i : ℕ) := up (Q*Q*Q) (a.t*(Q+i*a.Y)+(i+1)*a.C*Q)
def leftI : ℕ → ℕ
  | 0 => up (Q*Q*Q) ((Q-a.j)*a.t)
  | i+1 => a.rightI i

end Input

def scan (I R : ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | i, v, x::xs =>
    let w := up (x*I (i+1)) Q+up (v*R i) Q
    w :: scan I R (i+1) w xs

def row (I R : ℕ → ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs =>
    let v := up (x*I 0) Q
    v :: scan I R 0 v xs

def chain (R : ℕ → ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k+1, i, v => v :: chain R k (i+1) (up (v*R i) Q)

def power (q : ℕ) (R : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | k+1, i, v => power q R k (i+1) (up (v*R i) q)

def unit : ℕ → List ℕ
  | 0 => []
  | n+1 => Q :: List.replicate n 0

/-! Upper bounds for the six quantities in the comparison. -/
structure Output where
  P : ℕ
  E : ℕ
  l : ℕ
  r : ℕ
  T : ℕ
  W : ℕ
  deriving DecidableEq

def Input.run (a : Input) (n : ℕ) : Output :=
  let l := row a.leftI a.left (unit (n+1))
  let r := row a.rightI a.right (row a.rightI a.right (unit (n+1)))
  let t := row a.leftI a.left r
  ⟨(chain a.origin (n+1) 0 Q).sum,power Q a.left (n+1) 0 Q,(row a.leftI a.left l).sum,
    r.sum,t.sum,(row a.leftI a.left t).sum⟩

end Table

#print axioms Table.up_ok
end Erdos1020.Slice.Traces.Peak.Nodes
