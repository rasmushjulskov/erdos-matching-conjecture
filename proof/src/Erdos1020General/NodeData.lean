import Erdos1020General.OuterWire

/-! Finite two-node price. The list records the arguments of a signed divided difference, including repeated arguments. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

structure Data where
  j : ℝ
  v : ℝ
  C : ℝ
  jp : 0 < j
  ju : j < 1
  vp : 0 < v
  cp : 0 < C

namespace Data
variable (p : Data)

def a := p.v/p.C
def d := p.j*p.a
def B := p.C+p.d
def κ := p.C-p.d
def lam := 1-p.j
def tau := p.lam/p.j
def theta (z : ℝ) := z/p.tau
def base (i : ℕ) := p.a+(i:ℝ)*p.B
def step (i : ℕ) := p.a+(i:ℝ)*p.d

theorem ap : 0 < p.a := div_pos p.vp p.cp
theorem dp : 0 < p.d := mul_pos p.jp p.ap
theorem bp : 0 < p.B := add_pos p.cp p.dp
theorem lp : 0 < p.lam := sub_pos.mpr p.ju
theorem tp : 0 < p.tau := div_pos p.lp p.jp
theorem da : p.d < p.a := mul_lt_of_lt_one_left p.ap p.ju
theorem sp (i : ℕ) : 0 < p.step i :=
  add_pos_of_pos_of_nonneg p.ap (mul_nonneg (Nat.cast_nonneg _) p.dp.le)
theorem c_a : p.C*p.a = p.v := mul_div_cancel₀ _ p.cp.ne'
theorem c_d : p.C*p.d = p.j*p.v := by rw [d,mul_left_comm,p.c_a]
theorem diff : p.a-p.d = p.lam*p.a := by rw [d,lam]; ring
theorem td : p.tau*p.d = p.a-p.d := by
  rw [p.diff,tau,d]
  have z := p.jp
  field_simp
theorem theta_zero : p.theta 0 = 0 := zero_div _
theorem th {z : ℝ} (h : 0 ≤ z) : 0 ≤ p.theta z := div_nonneg h p.tp.le

def Safe (x : ℝ) := 0 < x+p.a
theorem safe {x : ℝ} (h : 0 ≤ x) : p.Safe x := add_pos_of_nonneg_of_pos h p.ap
theorem left {x : ℝ} (h : 0 ≤ x) : p.Safe (x-p.d) := by
  unfold Safe
  linarith only [h,p.da]
theorem right {x : ℝ} (h : 0 ≤ x) : p.Safe (x+p.C) :=
  p.safe (add_nonneg h p.cp.le)
theorem Safe.den {p : Data} {x : ℝ} (h : p.Safe x) (i : ℕ) : 0 < x+p.base i := by
  rw [base,← add_assoc]
  exact add_pos_of_pos_of_nonneg h (mul_nonneg (Nat.cast_nonneg _) p.bp.le)
theorem Safe.mono {p : Data} {x y : ℝ} (h : p.Safe x) (k : x ≤ y) : p.Safe y :=
  lt_of_lt_of_le h (add_le_add_left k _)

def term (p : Data) : ℕ → List ℝ → ℝ
  | 0, [] => 1
  | i+1, [] => 0
  | 0, x :: xs => p.term 0 xs / (x+p.base 0)
  | i+1, x :: xs =>
    (p.term (i+1) xs + p.step i*p.term i (x :: xs)) / (x+p.base (i+1))
termination_by i xs => (i,xs.length)

def dd (n : ℕ) (xs : List ℝ) := ∑ i ∈ range (n+1), p.term i xs
def phi (n : ℕ) (u : ℝ) := p.dd n [u]
def eta (n : ℕ) := ∏ i ∈ range (n+1), p.step i/(p.base (i+1)-p.d)
def kl (n : ℕ) (z : ℝ) := p.dd n [z-p.d,z-p.d]
def kr (n : ℕ) (z : ℝ) := p.dd n [z+p.C,z+p.C]
def Q (n : ℕ) (z : ℝ) := p.dd n [z-p.d,z+p.C]
def R (n : ℕ) (z : ℝ) := p.dd n [z-p.d,z+p.C,z+p.C]
def L (n : ℕ) (z : ℝ) := p.Q n z + (p.theta z+p.d)*p.dd n [z-p.d,z-p.d,z+p.C]
def T (n : ℕ) (z : ℝ) :=
  p.R n z + (p.theta z+p.d)*p.dd n [z-p.d,z-p.d,z+p.C,z+p.C]
def A (n : ℕ) (z : ℝ) := p.L n z-p.d*p.T n z
def beta (n : ℕ) (z : ℝ) := p.kr n z+(p.theta z+p.d)*((p.kl n z-p.kr n z)/p.B)
def F (n : ℕ) (z c : ℝ) := (p.theta z-c)*p.phi n (z+c)
def line (n : ℕ) (z c : ℝ) := -(p.theta z+p.d)*p.kl n z + (c+p.d)*p.beta n z

end Data

#print axioms Data.term
#print axioms Data.beta
#print axioms Data.eta
end Erdos1020.Slice.Traces.Peak.Nodes
