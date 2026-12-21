import Erdos1020General.DyadMoments

/-! The two nested polynomials for the logarithm and the divided difference. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice Slice.Parameters

namespace Make

variable {g : Grid} {t : Site g} {a b c D E : Ball} {z : ℝ} {m r : ℕ}

variable {f yp gx : ℕ → Ball}

theorem ok_L (h : Contains t a x) (q : Known t yp (fun i => y^i) (n+1))
    (p : Known t f (Parameters.coeff y) n) :
    Contains t ((total (fun i => mul g (yp i) (reci (i+1))) (n+1)).neg.add
      (mul g a (horner g a f 0 n))) (L x y n) := by
  have w := ok_horner (f := f) (w := Parameters.coeff y) h 0 n
    (fun j _ hj => p j (by omega))
  exact (ok_base q).neg.add (h.product w)

theorem ok_H (h : Contains t a x) (q : Known t gx (geo x) (n+1))
    (p : Known t f (Parameters.coeff y) n) :
    Contains t (horner g a (fun j => mul g (f j) (gx (j+1))) 0 n) (H x y n) := by
  unfold H
  apply ok_horner h
  intro j _ hj
  exact (p j (by omega)).product (q (j+1) (by omega))

theorem ok_logs (h : Contains t a x) (u : Contains t b y) (n : ℕ) :
    Contains t (logs g a b n).1 (L x y n) ∧ Contains t (logs g a b n).2 (H x y n) := by
  have yp := ok_powers u (n+1)
  have f := ok_moment yp
  have gx := ok_geometric h (n+1)
  have gy := ok_geometric u (n+1)
  have v := ok_list (ok_coeff f gy)
  exact ⟨ok_L h yp v,ok_H h gx v⟩

end Make

#print axioms Make.ok_L
#print axioms Make.ok_H
#print axioms Make.ok_logs
end Erdos1020.Dyad
