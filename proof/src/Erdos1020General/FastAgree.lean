import Erdos1020General.FastScore

/-! From a complete set of indexed coefficients to the exact agreement required by the sign proof. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

open Certificate
variable {D : ℕ} {a : Source} {l : Batch}

def Ready (m r : ℕ) (z : Region) (D : ℕ) (a : Source) (i : ℕ) (l : Batch) :=
  delivers m r z D i l ∧ fits a i l = true

theorem Ready.join {t : Batch} (u : Ready m r z D a i l)
    (v : Ready m r z D a j t) (h : i+l.length = j) :
    Ready m r z D a i (l++t) :=
  ⟨u.1.join v.1 h,fits_join u.2 v.2 h⟩

theorem delivers.agreeAt (d : delivers m r z D 0 l)
    (f : Key → ℝ) (hi : i < l.length)
    {x : ℝ} (e : (program m r z f)[i]? = some x) :
    dotAt (coordinate m z f) D (l[i]?.getD []) = x := by
  have fwd := rows_ok m r z f
  unfold delivers at d
  rw [List.drop_zero] at d
  have g := congrArg (fun t => t[i]?) d
  rw [List.getElem?_take_of_lt hi,List.getElem?_map,List.getElem?_eq_getElem hi] at g
  obtain ⟨p,hp,h⟩ := index fwd (show (rows m r z)[i]? = some (material m D z l[i]) from g)
  rw [e] at hp
  cases Option.some.inj hp
  rw [List.getElem?_eq_getElem hi,Option.getD_some,← formula]
  exact h _ rfl

theorem Ready.agreement (u : Ready m r z D a 0 l) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (hl : l.length = height (m+1) z) (e : mass l = (unpack a).length)
    (b : a.length = width z) : ArithmeticAgreement m r z (array D a m z) := by
  intro v
  have p := program_eq (z := z) (show Wire.Space ((m+1)*r-1) m r from ⟨hm,hr,rfl⟩) v
  rw [← p]
  intro i x eq
  have hi : i < height (m+1) z := by
    have q := (List.getElem?_eq_some_iff.mp eq).choose
    rw [p,rowCount] at q
    exact q
  simp only [Nat.zero_add,readAt,hi,↓reduceDIte]
  have first := score (coordinate m z v.get) D a u.2 e b (⟨i,hi⟩ : Fin (height (m+1) z))
  exact first.trans (u.1.agreeAt v.get (hl.symm ▸ hi) eq)

#print axioms Ready.join
#print axioms delivers.agreeAt
#print axioms Ready.agreement
end Erdos1020.Pocket.Fast
