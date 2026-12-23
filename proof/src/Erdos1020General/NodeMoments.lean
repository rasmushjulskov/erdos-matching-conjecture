import Erdos1020General.NodeLabels

/-! The second and third moments in the comparison, paired with functions of the parent slack in a bounded range. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {κ c b s l w : ℝ} {g : Row n → ℝ}

def drift (m r : ℕ) (c : ℝ) := share m r*((r-1:ℕ):ℝ)*c
def field (m r : ℕ) (G : Family n) (H : Row n → ℝ) (κ : ℝ) :=
  mix m r G H κ (3*(share m r*sums m r 2 G H))

variable (f : Frame m r M T)
include f

theorem second_id (hy : Y ∈ space (r-1) (Fin n)) :
    pow m r 2 G H Y-(1-inclusion m r)*energy m r G H =
      -(share m r*centre (r-1) (fun i => label m r G H i^2) Y)+
        (share m r^2*lowEnergy m r G H-lift m r G H Y^2) := by
  rw [second f hy,← second_balance f,centre,sums]
  ring

theorem third_id (hy : Y ∈ space (r-1) (Fin n)) (κ : ℝ) :
    pow m r 3 G H Y-κ*pow m r 2 G H Y =
      share m r*(1-((r-1:ℕ):ℝ)/n)*(sums m r 3 G H-κ*sums m r 2 G H)-
      share m r*centre (r-1) (field m r G H κ) Y-
      3*share m r*lift m r G H Y*lin (fun i => label m r G H i^2) Y+
      lift m r G H Y^2*(κ-2*lift m r G H Y) := by
  have a : lin (field m r G H κ) Y = lin (fun i => label m r G H i^3) Y-
      κ*lin (fun i => label m r G H i^2) Y-3*(share m r*sums m r 2 G H)*linear m r G H Y := by
    unfold field mix linear lin
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have b : ∑ i, field m r G H κ i = sums m r 3 G H-κ*sums m r 2 G H := by
    unfold field
    generalize 3*(share m r*sums m r 2 G H) = t
    have e : ∑ i, mix m r G H κ t i = sums m r 3 G H-κ*sums m r 2 G H-t*∑ i, label m r G H i := by
      unfold mix sums
      simp only [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e,label_zero,mul_zero,sub_zero]
  rw [third f hy,second f hy,centre,a,b,lift]
  ring

theorem lift_cap (hc : ∀ i, |label m r G H i| ≤ c) (hy : Y ∈ space (r-1) (Fin n)) :
    |lift m r G H Y| ≤ drift m r c := by
  have t := (share_pos f).le
  rw [lift,abs_mul,abs_of_nonneg t,drift,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ t
  have e := (abs_sum_le_sum_abs (label m r G H) Y).trans (sum_le_sum fun i _ => hc i)
  rw [sum_const,(mem_powersetCard.mp hy).2,nsmul_eq_mul] at e
  exact e

theorem second_pair (w0 : 0 < w) (s0 : 0 ≤ s)
    (h : ∀ Y ∈ space (r-1) (Fin n), l ≤ g Y ∧ g Y ≤ l+w)
    (e : ip (r-1) (centre (r-1) fun i => label m r G H i^2)
      (centre (r-1) fun i => label m r G H i^2) ≤ s^2) :
    -(share m r*(w*s/2+w*share m r*lowEnergy m r G H)) ≤
      ip (r-1) g (fun Y => pow m r 2 G H Y-(1-inclusion m r)*energy m r G H) := by
  have hr := f.hr
  have hn := f.within
  have t := share_pos f
  let P := centre (r-1) fun i => label m r G H i^2
  let V := share m r^2*lowEnergy m r G H
  let D := fun Y => V-lift m r G H Y^2
  have p := (abs_le.mp (pairing (by omega) (centre_mean (by omega) _) w0 s0 e h)).2
  have ne : (space (r-1) (Fin n)).Nonempty := powersetCard_nonempty.mpr (by simp; omega)
  have mid : avg (space (r-1) (Fin n)) (fun Y => lift m r G H Y^2) = V := by
    unfold V
    rw [← lift_square f]
    simp only [ip,dot,sq]
  have z : mean (r-1) D = 0 := by
    unfold mean D
    rw [avg_sub,avg_const ne,mid,sub_self]
  have split : ip (r-1) g (fun Y => pow m r 2 G H Y-(1-inclusion m r)*energy m r G H) =
      -(share m r*ip (r-1) P g)+ip (r-1) g D := by
    unfold ip dot
    rw [← avg_mul_left,← sub_eq_neg_add,← avg_sub]
    refine avg_congr fun Y hy => ?_
    dsimp only
    rw [second_id f hy]
    unfold P D V
    ring
  have v0 : 0 ≤ V := by
    rw [← mid]
    exact div_nonneg (sum_nonneg fun Y _ => sq_nonneg _) (Nat.cast_nonneg _)
  have low : -(w*V) ≤ ip (r-1) g D := by
    have q : ip (r-1) g D = avg (space (r-1) (Fin n)) (fun Y => (g Y-l)*D Y) := by
      simp only [sub_mul,avg_sub,avg_mul_left]
      rw [show avg (space (r-1) (Fin n)) D = 0 from z,mul_zero,sub_zero]
      rfl
    rw [q,← mid,← mul_neg,← sub_zero (w*_),← mul_zero w,← z]
    have a : ∀ Y ∈ space (r-1) (Fin n), -(w*lift m r G H Y^2) ≤ (g Y-l)*D Y := by
      intro Y hy
      have b := h Y hy
      have i := mul_nonneg (sub_nonneg.mpr b.1) v0
      have j := mul_le_mul_of_nonneg_right (show g Y-l ≤ w by linarith only [b.2])
        (sq_nonneg (lift m r G H Y))
      unfold D
      linarith only [i,j]
    have k := avg_mono a
    have o : avg (space (r-1) (Fin n)) (fun Y => -(w*lift m r G H Y^2)) = -(w*V) := by
      rw [← mid,← avg_mul_left,← zero_sub,← avg_const ne (0:ℝ),← avg_sub]
      exact avg_congr fun _ _ => by rw [zero_sub]
    rw [mid,z,mul_zero,sub_zero,mul_neg]
    exact o.symm.trans_le k
  rw [split]
  linear_combination share m r*p+low

theorem third_pair (w0 : 0 < w) (s0 : 0 ≤ s) (hc : ∀ i, |label m r G H i| ≤ c)
    (cut : sums m r 3 G H ≤ κ*sums m r 2 G H)
    (h : ∀ Y ∈ space (r-1) (Fin n), 0 ≤ g Y ∧ g Y ≤ w)
    (e : ip (r-1) (centre (r-1) (field m r G H κ)) (centre (r-1) (field m r G H κ)) ≤ s^2) :
    ip (r-1) g (fun Y => pow m r 3 G H Y-κ*pow m r 2 G H Y) ≤
      share m r*(w*s/2+w*(3*drift m r c*(((r-1:ℕ):ℝ)/n*sums m r 2 G H)+
        share m r*lowEnergy m r G H*(|κ|+2*drift m r c))) := by
  have hr := f.hr
  have hn := f.within
  have t := share_pos f
  let P := centre (r-1) (field m r G H κ)
  let S := lin fun i => label m r G H i^2
  have p := (abs_le.mp (pairing (l := 0) (by omega) (centre_mean (by omega) _) w0 s0 e
    (fun Y hy => by rw [zero_add]; exact h Y hy))).1
  have mid : avg (space (r-1) (Fin n)) (fun Y => lift m r G H Y^2) =
      share m r^2*lowEnergy m r G H := by
    rw [← lift_square f]
    simp only [ip,dot,sq]
  have ms : avg (space (r-1) (Fin n)) S = ((r-1:ℕ):ℝ)/n*sums m r 2 G H := by
    exact linear_mean (by omega) _
  have u : ((r-1:ℕ):ℝ)/n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast (show r-1 ≤ n by omega)) (Nat.cast_nonneg _)
  have a : ip (r-1) g (fun Y => pow m r 3 G H Y-κ*pow m r 2 G H Y) ≤
      -(share m r*ip (r-1) P g)+w*(3*share m r*drift m r c*avg (space (r-1) (Fin n)) S+
        (|κ|+2*drift m r c)*avg (space (r-1) (Fin n)) (fun Y => lift m r G H Y^2)) := by
    unfold ip dot
    rw [← avg_mul_left,← avg_mul_left,← avg_mul_left,← avg_add,← avg_mul_left,
      ← sub_eq_neg_add,← avg_sub]
    refine avg_mono fun Y hy => ?_
    dsimp only
    rw [third_id f hy]
    have b := h Y hy
    have k := abs_le.mp (lift_cap f hc hy)
    have s1 : 0 ≤ S Y := sum_nonneg fun i _ => sq_nonneg _
    have i1 := mul_nonneg b.1 (mul_nonneg (mul_nonneg t.le (sub_nonneg.mpr u))
      (sub_nonneg.mpr cut))
    have d0 : 0 ≤ drift m r c := (abs_nonneg _).trans (lift_cap f hc hy)
    have i2 : -(3*share m r*lift m r G H Y*S Y) ≤ 3*share m r*drift m r c*S Y := by
      have := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 3*share m r)
        (show 0 ≤ drift m r c+lift m r G H Y by linarith only [k.1])) s1
      linarith only [this]
    have i3 : lift m r G H Y^2*(κ-2*lift m r G H Y) ≤
        (|κ|+2*drift m r c)*lift m r G H Y^2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only [k.1,le_abs_self κ]) (sq_nonneg _)
    have i4 : 0 ≤ 3*share m r*drift m r c*S Y+(|κ|+2*drift m r c)*lift m r G H Y^2 := by
      positivity
    have i5 := mul_le_mul_of_nonneg_left (add_le_add i2 i3) b.1
    have i6 := mul_le_mul_of_nonneg_right b.2 i4
    change g Y*(_-_*P Y-3*share m r*lift m r G H Y*S Y+_) ≤ w*(_+_)-share m r*(P Y*g Y)
    linarith only [i1,i5,i6]
  apply a.trans
  rw [ms,mid]
  linear_combination share m r*p

#print axioms second_id
#print axioms third_id
#print axioms second_pair
#print axioms third_pair
end Erdos1020.Slice.Traces.Peak.Nodes
