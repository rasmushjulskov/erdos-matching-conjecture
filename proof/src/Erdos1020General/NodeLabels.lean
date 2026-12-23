import Erdos1020General.NodeSample

/-! Exact second and third moments of a new label at a fixed lower row. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}

def share (m r : ℕ) := xParam m*(1/(r:ℝ))
def sums (m r j : ℕ) (G : Family n) (H : Row n → ℝ) := ∑ i, label m r G H i^j
def lift (m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) := share m r*linear m r G H Y
def lowEnergy (m r : ℕ) (G : Family n) (H : Row n → ℝ) := variance (r-1) (label m r G H)
def mix (m r : ℕ) (G : Family n) (H : Row n → ℝ) (κ g : ℝ) (i : Fin n) :=
  label m r G H i*(label m r G H i^2-κ*label m r G H i-g)

variable (f : Frame m r M T)
include f

theorem share_pos : 0 < share m r := by
  have hr := f.hr
  exact mul_pos (x_pos f.hm) (by positivity)

theorem share_size : Clip.B n r = (share m r)⁻¹ := by
  have hr := f.hr
  have hm := f.hm
  have g := f.ground
  rw [Nat.succ_mul] at g
  rw [Clip.B,show n-(r-1)=m*r by omega,share,xParam,Nat.cast_mul]
  field_simp

theorem share_total : share m r*n = normF m r := by
  have hr := f.hr
  have hm := f.hm
  rw [share,pop_cast f,xParam]
  field_simp

theorem jump_label (hy : Y ∈ space (r-1) (Fin n)) {i : Fin n} (hi : i ∈ Yᶜ) :
    jump m r G H (insert i Y) Y = label m r G H i+lift m r G H Y := by
  have hr := f.hr
  change Outer.increment (lin _) _ _ = _
  rw [Outer.jump_shift (by omega) f.within (label_zero _ _ _ _) hy hi,Clip.shift,
    share_size f,div_inv_eq_mul,mul_comm (lin _ _)]
  rfl

theorem fresh (hy : Y ∈ space (r-1) (Fin n)) (u : Fin n → ℝ) :
    avg Yᶜ u = share m r*(∑ i, u i-lin u Y) := by
  rw [Clip.outside hy,share_size f,div_inv_eq_mul,mul_comm]
  rfl

theorem pow_eq (hy : Y ∈ space (r-1) (Fin n)) (j : ℕ) :
    pow m r j G H Y = avg Yᶜ (fun i => (label m r G H i+lift m r G H Y)^j) := by
  rw [pow,Clip.singleton_mean]
  exact avg_congr fun i hi => by rw [jump_label f hy hi]

theorem fresh_one (hy : Y ∈ space (r-1) (Fin n)) :
    avg Yᶜ (label m r G H) = -lift m r G H Y := by
  rw [fresh f hy,label_zero,lift,linear]
  ring

theorem second (hy : Y ∈ space (r-1) (Fin n)) :
    pow m r 2 G H Y = share m r*(sums m r 2 G H-lin (fun i => label m r G H i^2) Y)-
      lift m r G H Y^2 := by
  have hc := Clip.space_free f.within hy
  have a := fresh f hy (fun i => label m r G H i^2)
  have b := fresh_one (G := G) (H := H) f hy
  rw [pow_eq f hy]
  simp only [add_sq,avg_add,avg_mul_right,avg_mul_left,avg_const hc]
  rw [a,b,sums]
  ring

theorem third (hy : Y ∈ space (r-1) (Fin n)) :
    pow m r 3 G H Y = share m r*(sums m r 3 G H-lin (fun i => label m r G H i^3) Y)+
      3*lift m r G H Y*(share m r*(sums m r 2 G H-lin (fun i => label m r G H i^2) Y))-
      2*lift m r G H Y^3 := by
  have hc := Clip.space_free f.within hy
  have a := fresh f hy (fun i => label m r G H i^2)
  have d := fresh f hy (fun i => label m r G H i^3)
  have b := fresh_one (G := G) (H := H) f hy
  have e (x y : ℝ) : (x+y)^3 = x^3+3*y*x^2+3*y^2*x+y^3 := by ring
  rw [pow_eq f hy]
  simp only [e,avg_add,avg_mul_left,avg_const hc]
  rw [a,b,d,sums,sums]
  ring

theorem lift_square : ip (r-1) (lift m r G H) (lift m r G H) = share m r^2*lowEnergy m r G H := by
  have hr := f.hr
  have hn := f.within
  rw [lowEnergy,variance_eq (by omega) (by omega) (label_zero m r G H)]
  unfold ip dot mean
  rw [← avg_mul_left]
  exact avg_congr fun Y _ => by unfold lift linear; ring

omit f in
theorem energy_sum : energy m r G H = kap n r*sums m r 2 G H := rfl
omit f in
theorem lower_sum : lowEnergy m r G H = kap n (r-1:ℕ)*sums m r 2 G H := rfl

theorem second_balance :
    share m r*sums m r 2 G H-share m r*(((r-1:ℕ):ℝ)/n*sums m r 2 G H)-
      share m r^2*lowEnergy m r G H = (1-inclusion m r)*energy m r G H := by
  have hr := f.hr
  have hm := f.hm
  have nn := pop_cast f
  have g := Ordered.Sections.factor_pos m r
  have r0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have m0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have e : (n:ℝ) = m*r+r-1 := by
    have g := f.ground
    rw [Nat.succ_mul] at g
    have : n+1 = m*r+r := by omega
    have t : (n:ℝ)+1 = m*r+r := by exact_mod_cast this
    linarith only [t]
  have mr : (1:ℝ) < m*r := by exact_mod_cast (show 1 < m*r by nlinarith)
  have n1 : (0:ℝ) < n := by rw [e]; linarith
  have r1 : (1:ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have n2 : (0:ℝ) < n-1 := by linarith only [e,mr,r1]
  rw [energy_sum,lower_sum,Low.failure hr,kap,kap,share,xParam,Nat.cast_sub (by omega : 1 ≤ r),
    Nat.cast_one]
  have q : normF m r = (n:ℝ)/(m*r) := by rw [nn]; field_simp
  rw [q]
  have c : (n:ℝ)-(r-1) = m*r := by rw [e]; ring
  rw [c]
  field_simp
  rw [e]
  ring

#print axioms jump_label
#print axioms second
#print axioms third
#print axioms lift_square
#print axioms second_balance
end Erdos1020.Slice.Traces.Peak.Nodes
