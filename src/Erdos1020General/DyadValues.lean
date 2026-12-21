import Erdos1020General.DyadAcross

/-! Every compiled coefficient encloses the evaluated rational expression. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Symbolic

variable {g : Grid} {t : Site g} {v : Inputs} {p : Point}

noncomputable def variableAt (s : Point) : ℕ → ℝ
  | 0 => s.m
  | 1 => s.r
  | 2 => s.b
  | 3 => s.B
  | 4 => s.bt
  | 5 => s.Bt
  | _ => s.g

def Covers (t : Site g) (v : Inputs) (s : Point) :=
  ∀ i, Contains t (v.read i) (variableAt s i)

theorem by_powers (s : Point) (a : Power) :
    ((factors a).map (variableAt s)).prod = Power.atPoint s a := by
  simp [factors,List.map_replicate,List.prod_replicate,variableAt,Power.atPoint,mul_assoc]

theorem Across.get_map {a : Array Ball} {b : Array α} {f : α → ℝ}
    (h : Across (Contains t) a (b.map f)) {y : Ball} {x : α}
    (start : Contains t y (f x)) (i : ℕ) :
    Contains t (a[i]?.getD y) (f (b[i]?.getD x)) := by
  simpa only [Array.getElem?_map,Option.getD_map] using h.read start i

theorem linear_ok {ps : Array Power} {vs : Array Ball}
    (h : Across (Contains t) vs (ps.map (Power.atPoint p))) (l : Terms ℕ ℤ) :
    Contains t (linear vs l) (P.eval p (l.map fun (i,c) => (powerAt ps i,c))) := by
  have one : Contains t (Ball.literal 1) (Power.atPoint p {}) := by
    simpa [Power.atPoint] using Contains.literal t 1
  induction l with
  | nil => simpa [linear] using Contains.literal t 0
  | cons a l ih =>
    rcases a with ⟨i,c⟩
    rw [List.map_cons,P.eval,val_cons]
    exact ((h.get_map one i).times c).add ih

theorem values_ok {ps : Array P} {L : Linear} {c : Chain}
    (l : lines ps = some L) (q : Chain.compile (L.powers.map factors) = some c)
    (h : Covers t v p) :
    Across (Contains t) (values g v L c) (ps.map (P.eval p)) := by
  have eq : restoreLinear L = ps := by
    unfold lines at l
    dsimp only at l
    split at l
    · rename_i e; cases l; exact e
    contradiction
  have rel := Chain.evaluate_ok q h
  simp only [Array.map_map,Function.comp_def,by_powers] at rel
  rw [← eq,restoreLinear,Array.map_map]
  exact Across.maps _ (linear_ok rel)

noncomputable def recip (p : Point) (D : Bank) (i : ℕ) :=
  (P.eval p (entry D i))⁻¹

theorem by_divisors (p : Point) (D : Bank) (l : List ℕ) :
    (l.map (recip p D)).prod = (den p D l)⁻¹ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,ih]
    simp [den,recip,mul_comm]

theorem divisors_ok {D : Bank} {a : Array Ball} {palette : Array Frac} {c : Chain}
    (q : Chain.compile (palette.map Frac.ds) = some c)
    (h : Across (Contains t) a (D.map (P.eval p))) :
    Across (Contains t) (c.evaluate g (retrieve (a.map (Ball.inverse g))))
      (palette.map fun f => (den p D f.ds)⁻¹) := by
  have e := h.lift (S := Contains t) (f := Ball.inverse g) (k := fun x => x⁻¹)
    (fun _ _ h => h.inverse)
  rw [Array.map_map] at e
  have one : Contains t (Ball.literal 1) (((fun x : ℝ => x⁻¹) ∘ P.eval p) (P.literal 1)) := by
    simpa using Contains.literal t 1
  have w (i : ℕ) : Contains t (retrieve (a.map (Ball.inverse g)) i) (recip p D i) :=
    e.get_map one i
  simpa only [Array.map_map,Function.comp_def,by_divisors] using Chain.evaluate_ok q w

theorem coefficients_ok {D : Bank} {palette : Array Frac} {c : Compiled}
    (q : compile D palette = some c) (h : Covers t v p) :
    Across (Contains t) (coefficients g v c) (palette.map (Frac.eval p D)) := by
  simp only [compile,bind,pure,Option.bind_eq_some_iff,
    Option.some.injEq] at q
  obtain ⟨a,ha,b,hb,A,hA,B,hB,C,hC,rfl⟩ := q
  have n := values_ok ha hA h
  have b := divisors_ok hC (values_ok hb hB h)
  have e := n.zip (T := Contains t) (f := Ball.product g) (k := (· * ·)) b
    (fun _ _ _ _ p q => p.product q)
  unfold Frac.eval
  simpa only [coefficients,Array.map_map,Array.zipWith_map,Array.zipWith_self,
    Function.comp_def,div_eq_mul_inv] using e

theorem coefficient_ok {D : Bank} {palette : Array Frac} {c : Compiled}
    (q : compile D palette = some c) (h : Covers t v p) (i : ℕ) :
    Contains t ((coefficients g v c)[i]?.getD (Ball.literal 0))
      (Frac.eval p D (coefficient palette i)) := by
  exact (coefficients_ok q h).get_map (x := Frac.nat 0)
    (by simpa using Contains.literal t 0) i

#print axioms by_powers
#print axioms linear_ok
#print axioms values_ok
#print axioms divisors_ok
#print axioms coefficients_ok
#print axioms coefficient_ok
end Erdos1020.Dyad
