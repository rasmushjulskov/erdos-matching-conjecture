import Erdos1020General.PeakRecenter

/-! The two free projection vectors and the recentered global vector satisfy an identity before taking any norms. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

open Ordered.Sections

variable {a i : Fin n}

private theorem mix_vectors {P t : ℝ} (t0 : 1 ≤ t) (h : t+1 < P) (U V y s : ℝ) :
    (P-1)/(P-(t+1))*(V-(y-(t+1)/(P-t)*s)) =
      (1+t/(P-(t+1))) *
        (P/(P-t)*(t/P*U+(1-t/P)*V-y)+s/(P-t)) -
        t/(P-(t+1))*((P-1)/(P-t)*(U-(y+s))) := by
  have a : 0 < P-t := by linarith
  have b : 0 < P-(t+1) := by linarith
  have c : 0 < P := by linarith
  field_simp
  ring

theorem vector (p : Frame m r M T) (G : Family n) (H : Row n → ℝ) (hi : i ∈ ground a) :
    minus m r a G H i =
      (1+lo r (n-r))*free m r a G H i - lo r (n-r)*plus m r a G H i := by
  have hr := p.hr
  have ex := extra_room p
  let f := scaled m r G H
  have ps : ((ground a).card:ℝ) = (n:ℝ)-1 := by
    rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have z := mix_vectors (P := (n:ℝ)-1) (t := (r:ℝ)-1)
    (by have q : (3:ℝ) ≤ r := by exact_mod_cast hr
        linarith)
    (by have q : (r:ℝ)+1 < n := by exact_mod_cast (by omega : r+1 < n)
        linarith)
    (Traces.link (r-1) (part a f) (ground a) i) (Traces.link r f (ground a) i)
    (mean r f) (shift m r G H a)
  rw [minus,plus,free,← coord_scaled p,coord,coord,coord,
    on_average p,off_average p,link_expand p a i hi,
    card_univ,Fintype.card_fin,inflation,inflation,inflation,lo,rate,
    Nat.cast_sub (by omega : 1 ≤ n-r),Nat.cast_sub (by omega : r ≤ n),ps,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one]
  rw [sub_add_cancel] at z
  rw [show (n:ℝ)-1-(r-1) = n-r by ring,
    show (n:ℝ)-1-r = n-r-1 by ring] at z ⊢
  exact z

theorem linear_split (p : Frame m r M T) (G : Family n) (H : Row n → ℝ)
    (sub : X ⊆ ground a) :
    lin (minus m r a G H) X =
      (1+lo r (n-r))*lin (free m r a G H) X - lo r (n-r)*lin (plus m r a G H) X := by
  unfold lin
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => vector p G H (sub hi)

#print axioms vector
#print axioms linear_split
end Erdos1020.Slice.Traces.Peak
