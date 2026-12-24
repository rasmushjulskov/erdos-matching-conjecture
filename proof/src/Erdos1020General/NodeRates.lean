import Erdos1020General.NodeRows

/-! The rounded rates cover every price in a range of the parameters. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Table

structure Covers (a : Input) (p : Data) : Prop where
  Y : (a.Y:ℝ) ≤ Q*p.j
  j : Q*p.j ≤ (a.j:ℝ)
  j1 : a.j < Q
  u : (a.u:ℝ)*p.a ≤ Q*p.C
  t : (a.t:ℝ) ≤ Q*p.a
  C : (a.C:ℝ) ≤ Q*p.C
  t0 : 0 < a.t

theorem up_quot {N B : ℕ} (h : 0 < B) : (N:ℝ)/B ≤ (up (Q*N) B:ℝ)/Q := by
  have q := Qr
  rw [le_div_iff₀ q]
  apply le_trans (le_of_eq _) (up_ok h)
  push_cast
  ring

theorem up_inv {B : ℕ} (h : 0 < B) : (Q:ℝ)^2/B ≤ (up (Q*Q*Q) B:ℝ)/Q := by
  have t := up_quot (N := Q*Q) h
  rw [← mul_assoc] at t
  apply le_trans (le_of_eq _) t
  push_cast
  ring

/-! A linear function on an interval is nonnegative when both endpoints are. -/
theorem between {a b x l h : ℝ} (lx : l ≤ x) (xh : x ≤ h) (f : 0 ≤ a+b*l) (g : 0 ≤ a+b*h) :
    0 ≤ a+b*x := by
  rcases le_total 0 b with k|k
  · linarith only [f,mul_le_mul_of_nonneg_left lx k]
  · linarith only [g,mul_le_mul_of_nonpos_left xh k]

namespace Covers
variable {a : Input} {p : Data} (h : Covers a p)

theorem step_eq (p : Data) (i : ℕ) : p.step i = p.a*(1+i*p.j) := by
  rw [Data.step,Data.d]; ring

include h

theorem left (i : ℕ) : p.step i/(0-p.d+p.base (i+1)) ≤ (a.left i:ℝ)/Q := by
  have q := Qr
  have den : 0-p.d+p.base (i+1) = p.a*(1+i*p.j)+(i+1)*p.C := by
    rw [Data.base,Data.B,Data.d]; push_cast; ring
  have a0 := p.ap
  have c0 := p.cp
  have j0 := p.jp
  have B0 : 0 < Q+i*a.j+(i+1)*a.u := by have := Q_pos; positivity
  apply le_trans _ (up_quot B0)
  rw [den,step_eq,div_le_div_iff₀ (by positivity) (by exact_mod_cast B0)]
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have t := mul_le_mul_of_nonneg_left h.j i0
  have v := mul_le_mul_of_nonneg_right h.u (show 0 ≤ (i+1)*(1+i*p.j) by positivity)
  have w := mul_le_mul_of_nonneg_right t (show 0 ≤ ((i:ℝ)+1)*p.C by positivity)
  push_cast
  linarith only [v,w]

theorem mobius {i l M : ℕ} (e : (Q+i*a.Y:ℝ)/(Q+(i+1)*a.Y+l*a.u) ≤ (M:ℝ)/Q)
    (f : (Q+i*a.j:ℝ)/(Q+(i+1)*a.j+l*a.u) ≤ (M:ℝ)/Q) :
    p.step i/(p.a*(1+(i+1)*p.j)+l*p.C) ≤ (M:ℝ)/Q := by
  have q := Qr
  have a0 := p.ap
  have c0 := p.cp
  have j0 := p.jp
  rw [div_le_div_iff₀ (by positivity) q] at e f ⊢
  have t := between h.Y h.j (a := M*(Q+l*a.u)-Q*Q) (b := M*(i+1)-i*Q)
    (by linarith only [e]) (by linarith only [f])
  have v := mul_nonneg t a0.le
  have w := mul_le_mul_of_nonneg_right h.u (show (0:ℝ) ≤ M*l by positivity)
  rw [step_eq]
  apply le_of_mul_le_mul_left _ q
  linarith only [v,w]

theorem right (i : ℕ) : p.step i/(0+p.C+p.base (i+1)) ≤ (a.right i:ℝ)/Q := by
  have q := Qr
  have q0 := Q_pos
  have den : 0+p.C+p.base (i+1) = p.a*(1+(i+1)*p.j)+((i+2:ℕ):ℝ)*p.C := by
    rw [Data.base,Data.B,Data.d]; push_cast; ring
  rw [den]
  apply h.mobius
  · have t := up_quot (N := Q+i*a.Y) (B := Q+(i+1)*a.Y+(i+2)*a.u) (by positivity)
    push_cast at t ⊢
    exact t.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) q.le)
  · have t := up_quot (N := Q+i*a.j) (B := Q+(i+1)*a.j+(i+2)*a.u) (by positivity)
    push_cast at t ⊢
    exact t.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) q.le)

theorem origin (i : ℕ) : p.step i/(0+p.base (i+1)) ≤ (a.origin i:ℝ)/Q := by
  have q := Qr
  have q0 := Q_pos
  have den : 0+p.base (i+1) = p.a*(1+(i+1)*p.j)+((i+1:ℕ):ℝ)*p.C := by
    rw [Data.base,Data.B,Data.d]; push_cast; ring
  rw [den]
  apply h.mobius
  · have t := up_quot (N := Q+i*a.Y) (B := Q+(i+1)*a.Y+(i+1)*a.u) (by positivity)
    push_cast at t ⊢
    exact t.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) q.le)
  · have t := up_quot (N := Q+i*a.j) (B := Q+(i+1)*a.j+(i+1)*a.u) (by positivity)
    push_cast at t ⊢
    exact t.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) q.le)

theorem inverse {D : ℝ} {B : ℕ} (b : 0 < B) (e : (B:ℝ) ≤ Q^2*D) :
    1/D ≤ (up (Q*Q*Q) B:ℝ)/Q := by
  have := h
  have q := Qr
  have b0 : (0:ℝ) < B := by exact_mod_cast b
  have d0 : 0 < D := pos_of_mul_pos_right (b0.trans_le e) (by positivity)
  apply le_trans _ (up_inv b)
  rw [div_le_div_iff₀ d0 b0]
  linarith only [e]

theorem rightI (i : ℕ) : 1/(0+p.C+p.base i) ≤ (a.rightI i:ℝ)/Q := by
  have t0 := h.t0
  have q0 := Q_pos
  have q := Qr
  apply h.inverse (by positivity)
  have den : 0+p.C+p.base i = p.a*(1+i*p.j)+(i+1)*p.C := by
    rw [Data.base,Data.B,Data.d]; ring
  rw [den]
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg _
  have j0 := p.jp
  have t := mul_le_mul h.t (add_le_add_right (mul_le_mul_of_nonneg_left h.Y i0) (Q:ℝ))
    (by positivity) (mul_pos q p.ap).le
  have u := mul_le_mul_of_nonneg_right h.C (show (0:ℝ) ≤ (i+1)*Q by positivity)
  push_cast
  linarith only [t,u]

theorem leftI (i : ℕ) : 1/(0-p.d+p.base i) ≤ (a.leftI i:ℝ)/Q := by
  cases i with
  | zero =>
    have q := Qr
    have s := Nat.sub_pos_of_lt h.j1
    have t0 := h.t0
    apply h.inverse (by positivity)
    have den : 0-p.d+p.base 0 = p.a*(1-p.j) := by rw [Data.base,Data.d]; push_cast; ring
    rw [den,Nat.cast_mul,Nat.cast_sub h.j1.le]
    have k : 0 ≤ (Q:ℝ)-a.j := sub_nonneg.mpr (by exact_mod_cast h.j1.le)
    have u := mul_le_mul (sub_le_sub_left h.j (Q:ℝ)) h.t (Nat.cast_nonneg _)
      (k.trans (sub_le_sub_left h.j _))
    linarith only [u]
  | succ i =>
    have e : 0-p.d+p.base (i+1) = 0+p.C+p.base i := by
      rw [Data.base,Data.base,Data.B]; push_cast; ring
    rw [e]
    exact h.rightI i

end Covers
end Table

#print axioms Table.Covers.left
#print axioms Table.Covers.right
#print axioms Table.Covers.origin
#print axioms Table.Covers.rightI
#print axioms Table.Covers.leftI
end Erdos1020.Slice.Traces.Peak.Nodes
