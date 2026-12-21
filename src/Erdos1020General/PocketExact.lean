import Erdos1020General.DyadTheorem

/-! Read a selected row on an integer parameter pair with exact rational arithmetic. -/

namespace Erdos1020.Pocket

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

def weight (k r : ℕ) : ℚ :=
  let v := k*r-1
  let f := (Dyad.Make.choose (v-(k-1)) r : ℚ) / Dyad.Make.choose v r
  let g := ((Dyad.Make.choose v (r-1) - Dyad.Make.choose (v-(k-1)) (r-1) : ℕ) : ℚ) /
    Dyad.Make.choose v (r-1)
  f / (g+f)

theorem weight_cast (k r : ℕ) : (weight k r : ℝ) = lowWeight k r := by
  simp [weight,lowWeight,Slice.failure,Slice.target,Twin.star,Dyad.Make.ok_choose]

def power (m r : ℕ) (p : Power) : ℚ :=
  (m:ℚ)^p.m * (r:ℚ)^p.r * weight (m+1) r ^ p.b * weight m r ^ p.B *
    weight (m+1) (r-1) ^ p.bt * weight m (r-1) ^ p.Bt *
    ((weight m r - weight (m+1) r)*m)^p.g

def poly (m r : ℕ) (p : P) := (p.map fun i => power m r i.1 * (i.2:ℚ)).sum

def fraction (m r : ℕ) (v : Frac) : ℚ :=
  poly m r v.num / ((v.ds.map fun j => poly m r (entry Gate.bank j)).prod)

theorem power_cast (p : Power) : (power m r p : ℝ) = p.atPoint (actual m r) := by
  simp only [power,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,weight_cast,
    Rat.cast_sub,Power.atPoint,actual,Wire.source]

theorem poly_cast (p : P) : (poly m r p : ℝ) = P.eval (actual m r) p := by
  induction p with
  | nil => simp [poly]
  | cons t l ih =>
    simp only [poly,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,power_cast,
      Rat.cast_intCast] at *
    rw [ih]
    simp [P.eval,val]

theorem den_cast (l : List ℕ) :
    (((l.map fun j => poly m r (entry Gate.bank j)).prod : ℚ) : ℝ) = den (actual m r) Gate.bank l := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.map_cons,List.prod_cons,Rat.cast_mul,poly_cast,ih,den_cons]

theorem fraction_cast (v : Frac) :
    (fraction m r v : ℝ) = Frac.eval (actual m r) Gate.bank v := by
  rw [fraction,Rat.cast_div,poly_cast,den_cast]
  rfl

abbrev Vector := List (ℕ × ℚ)

def keys (m : ℕ) (z : Region) (c : List ℕ) :=
  (c.map fun j => sorted (wordAt (m+1) z j)).toArray

def unitPrice (m r : ℕ) (z : Region) (c : List ℕ) (x : Word × Frac) : Option (ℕ × ℚ) :=
  let v := keys m z c
  (priced v (routes v) x).map fun i => (i.1, fraction m r i.2)

def read (m r : ℕ) (z : Region) (c : List ℕ) (i : ℕ) : Option Vector := do
  let row ← (table m r z)[i]?.join
  row.mapM (unitPrice m r z c)

noncomputable def dot (v : ℕ → ℝ) (l : Vector) : ℝ :=
  (l.map fun x => v x.1 * x.2).sum

noncomputable def restriction (m : ℕ) (z : Region) (f : Key → ℝ) (c : List ℕ) (i : ℕ) :=
  coordinate m z f (c[i]?.getD 0)

def cols (m : ℕ) : List ℕ := [0,4,5,45,46,47,48,50,if m < 4 then 52 else 107]

#print axioms weight_cast
#print axioms power_cast
#print axioms poly_cast
#print axioms fraction_cast
end Erdos1020.Pocket
