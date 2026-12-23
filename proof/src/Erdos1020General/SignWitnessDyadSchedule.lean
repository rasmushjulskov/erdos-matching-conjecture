import Erdos1020General.SignWitnessDyadChain

/-! Check the exact lists multiplied by each shared subexpression.
This avoids any dependence on the hash table used to suggest a chain.
The statement concerns the actual Chain.run with List.cons. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad
open Erdos1020.Symbolic (Power Frac Linear Bank Layout restoreLinear)

abbrev Lists := ℕ → List ℕ
variable {n m k : ℕ} {a : Nodes} {x : Lists} {y : ℕ → ℕ} {f : Lists}

def link (a : Nodes) (x : Lists) (i : ℕ) :=
  decide ((a i).1 :: get (i+1) x [] (a i).2 = x (i+1))

def emit (n : ℕ) (x : Lists) (y : ℕ → ℕ) (f : Lists) (i : ℕ) :=
  decide (get (n+1) x [] (y i) = f i)

theorem trace_prefix (head : x 0 = []) (edges : ∀ i < n, link a x i = true) :
    (part 0 n a).foldl (Chain.row ([] : List ℕ) List.cons) #[[]] = vec (n+1) x := by
  induction n with
  | zero =>
    change #[([] : List ℕ)] = vec 1 x
    apply Array.toList_inj.mp
    rw [vec_list,← head]; rfl
  | succ n ih =>
    rw [part_add,Nat.zero_add,List.foldl_append,ih (fun i hi => edges i (by omega))]
    change (vec (n+1) x).push ((a n).1 :: (((vec (n+1) x)[(a n).2]?).getD [])) = _
    have e : (a n).1 :: get (n+1) x [] (a n).2 = x (n+1) :=
      of_decide_eq_true (edges n (by omega))
    rw [vec_get,e,vec_push]

theorem trace_eq (head : x 0 = []) (edges : every (link a x) 0 n = true)
    (out : every (emit n x y f) 0 m = true) :
    (stage n a m y).run [] List.cons = vec m f := by
  simp only [stage,Chain.run,trace_prefix head (a := a) (n := n)
    (fun _ hi => every_at edges hi),vec_map,vec_get]
  exact vectors fun _ hi => of_decide_eq_true (every_at out hi)

theorem trace_powers {ps : ℕ → Power} (head : x 0 = [])
    (edges : every (link a x) 0 n = true)
    (out : every (emit n x y (fun i => Erdos1020.Dyad.factors (ps i))) 0 m = true) :
    (stage n a m y).run [] List.cons = (vec m ps).map Erdos1020.Dyad.factors := by
  rw [vec_map,trace_eq head edges out]

/-- The arithmetic does not depend on the algorithm that chose the common
powers or the traversal order of the dependency graph. -/
structure Compiles (D : Bank) (palette : Array Frac) (c : Compiled) : Prop where
  numerators : restoreLinear c.numerators = palette.map Frac.num
  denom : restoreLinear c.denom = D
  powers : c.powers.run [] List.cons = c.numerators.powers.map Erdos1020.Dyad.factors
  denomPowers : c.denomPowers.run [] List.cons = c.denom.powers.map Erdos1020.Dyad.factors
  divisors : c.divisors.run [] List.cons = palette.map Frac.ds

theorem packed_valid {D : Bank} {p : Array Power} {fs : Forms} {divs : Lists}
    {den : Linear} {ac bc cc : Chain}
    (a : ac.run [] List.cons = p.map Erdos1020.Dyad.factors)
    (b : bc.run [] List.cons = den.powers.map Erdos1020.Dyad.factors)
    (c : cc.run [] List.cons = vec n divs)
    (d : restoreLinear den = D) :
    Compiles D (Array.zipWith Frac.mk (restoreLinear ⟨p,vec n fs⟩) (vec n divs))
      ⟨⟨p,vec n fs⟩,den,ac,bc,cc⟩ := by
  refine ⟨?_,d,a,b,?_⟩
  · simp only [restoreLinear,vec_map,vec_zip]
  · simp only [restoreLinear,vec_map,vec_zip,c]

#print axioms trace_eq
#print axioms trace_powers
#print axioms packed_valid
end Erdos1020.Slice.SignWitness.Replay
