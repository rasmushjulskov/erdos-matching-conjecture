import Erdos1020General.RankRemainder

/-! A line below both degree bounds. The two endpoint constraints suffice, including the case of zero slope increment. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Low
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {i : Fin n} {Y : Row n}

structure Plan (α : Type) where
  S : α
  Q : α
  p : α
  q : α
  bump : α
  vc : α
  K : α
  top : α

def Plan.nu (d : Plan ℝ) := d.p+d.bump
def Plan.cut (d : Plan ℝ) (v : ℝ) := d.K+d.nu*v

structure Plan.Valid (d : Plan ℝ) : Prop where
  s0 : 0 ≤ d.S
  q0 : 0 ≤ d.Q
  p0 : 0 ≤ d.p
  pq : d.p ≤ d.q
  dn : 0 ≤ d.bump
  vc0 : 0 ≤ d.vc
  k0 : 0 ≤ d.K
  endpt : d.bump*(d.top-d.vc) ≤ (d.q-d.p)*d.top

theorem Plan.Valid.nu0 {d : Plan ℝ} (h : d.Valid) : 0 ≤ d.nu := add_nonneg h.p0 h.dn

theorem Plan.Valid.rotate {d : Plan ℝ} (h : d.Valid) {v z : ℝ} (vm : v ≤ d.top)
    (a : d.p*v ≤ z) (b : d.vc < v → d.q*v ≤ z) :
    d.nu*v-d.bump*d.vc ≤ z := by
  unfold Plan.nu
  rcases le_or_gt v d.vc with e|e
  · linarith only [a,mul_le_mul_of_nonneg_left e h.dn]
  rcases le_total d.bump (d.q-d.p) with u|u
  · linarith only [b e,mul_le_mul_of_nonneg_right u (h.vc0.trans e.le),
      mul_nonneg h.dn h.vc0]
  linarith only [b e,h.endpt,mul_le_mul_of_nonneg_right u (sub_nonneg.mpr vm)]

def tiltRate (m r : ℕ) :=
  1/(r:ℝ)*normF m r*(lowWeight m r*normF m r-xParam m)

structure Prices (d : Plan ℝ) (m r : ℕ) (e h v : ℝ) : Prop extends d.Valid where
  s : singleCap m r h ≤ d.S
  rebate : ∃ t, 0 ≤ t ∧ t ≤ 1-xParam m^2 ∧ t ≤ gap m r ∧ singleCap m r h - t*(13/50) ≤ d.Q
  low : d.p*d.S ≤ tiltRate m r
  high : d.q*d.Q ≤ tiltRate m r
  cap : d.Q*(1-h) ≤ lowWeight (m+1) r*d.vc
  first : lowWeight (m+1) r*(d.K+d.bump*d.vc) ≤ normF m r*upWeight m r*e
  last : d.nu*h ≤ lowWeight (m+1) r
  bound : v ≤ d.top

theorem tilt_eq (m r : ℕ) :
    ((r-1:ℕ):ℝ)*tiltRate m r = normF m r * remR r * (lowWeight m r*normF m r-xParam m) := by
  unfold tiltRate remR Ordered.Sections.R
  ring

theorem purchase {m r : ℕ} {e h p v c : ℝ} {d : Plan ℝ}
    (b : 0 < lowWeight (m+1) r) (h0 : 0 ≤ h-p)
    (a : Prices d m r e h v) (c0 : 0 ≤ c)
    (u : lowWeight (m+1) r*v-c ≤ ((r-1:ℕ):ℝ)*d.S*(h-p))
    (z : lowWeight (m+1) r*v-c ≤
      max (((r-1:ℕ):ℝ)*d.Q*(h-p)) (d.Q*(1-h))) :
    lowWeight (m+1) r*(d.cut v-average m r e h p) ≤ d.nu*c := by
  let B := lowWeight (m+1) r
  let l := ((r-1:ℕ):ℝ)
  let t := v-c/B
  have be : B*t = B*v-c := by unfold t; rw [mul_sub,mul_div_cancel₀ _ b.ne']
  have m1 : t ≤ d.top := (sub_le_self _ (div_nonneg c0 b.le)).trans a.bound
  have bz : d.nu*t-d.bump*d.vc ≤ l*tiltRate m r*(h-p)/B := by
    apply a.toValid.rotate m1
    · rw [le_div_iff₀ b]
      have k := mul_le_mul_of_nonneg_left u a.p0
      have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a.low
        (by unfold l; positivity : 0 ≤ l)) h0
      unfold l B at *
      linarith only [k,j,congrArg (d.p * ·) be]
    intro lt
    have k1 : d.Q*(1-h) < B*v-c :=
      a.cap.trans_lt ((mul_lt_mul_of_pos_left lt b).trans_eq be)
    have k := mul_le_mul_of_nonneg_left ((le_max_iff.mp z).resolve_right (not_le.mpr k1))
      (a.p0.trans a.pq)
    have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a.high
      (by unfold l; positivity : 0 ≤ l)) h0
    rw [le_div_iff₀ b]
    unfold l B at *
    linarith only [k,j,congrArg (d.q * ·) be]
  rw [le_div_iff₀ b] at bz
  dsimp only [l,B] at be bz
  rw [tilt_eq] at bz
  rw [Plan.cut,average,mul_sub,← mul_assoc (lowWeight (m+1) r) (normF m r/_),
    mul_div_cancel₀ _ b.ne']
  have pay := a.first
  have a1 := congrArg (d.nu * ·) be
  linarith only [pay,a1,bz]

#print axioms Plan.Valid.rotate
#print axioms purchase
end Erdos1020.Slice.Traces.Low
