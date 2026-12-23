import Erdos1020General.SignWitnessDyadIndex

/-! Validate the shared products in a Dyad.Compiled table. Intermediate
results are Ball literals. The dependency links, products, fallback
values, output indices and zip are exactly those of Chain.run. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad Erdos1020.Symbolic

abbrev Nodes := ℕ → ℕ × ℕ
abbrev Values := ℕ → Ball
abbrev Forms := ℕ → Terms ℕ ℤ
variable {n m k : ℕ} {a : Nodes} {x y w u v f h : Values} {g : Grid}

def stage (n : ℕ) (a : Nodes) (m : ℕ) (out : ℕ → ℕ) : Chain :=
  ⟨part 0 n a,vec m out⟩

def step (g : Grid) (args : Values) (a : Nodes) (v : Values) (i : ℕ) :=
  Ball.product g (args (a i).1) (get (i+1) v (Ball.literal 1) (a i).2)

def trial (g : Grid) (args : Values) (a : Nodes) (v : Values) :=
  checkBall (step g args a v) (fun i => v (i+1))

theorem chainPrefix {args : Values} (head : v 0 = Ball.literal 1)
    (checks : ∀ i < n, trial g args a v i = true) :
    (part 0 n a).foldl (Chain.row (Ball.literal 1) (fun i q => Ball.product g (args i) q))
      #[Ball.literal 1] = vec (n+1) v := by
  induction n with
  | zero =>
    change #[Ball.literal 1] = vec 1 v
    apply Array.toList_inj.mp
    rw [vec_list,← head]
    rfl
  | succ n ih =>
    rw [part_add,Nat.zero_add,List.foldl_append,ih (fun i hi => checks i (by omega))]
    have e : step g args a v n = v (n+1) := ball_eq (checks n (by omega))
    change (vec (n+1) v).push
      (Ball.product g (args (a n).1) (((vec (n+1) v)[(a n).2]?).getD (Ball.literal 1))) = _
    rw [vec_get]
    change (vec (n+1) v).push (step g args a v n) = _
    rw [e,vec_push]

def pick (n : ℕ) (v : Values) (out : ℕ → ℕ) (i : ℕ) :=
  get (n+1) v (Ball.literal 1) (out i)

theorem stage_eq {args : Values} (head : v 0 = Ball.literal 1)
    (checks : every (trial g args a v) 0 n = true) (m : ℕ) (out : ℕ → ℕ) :
    (stage n a m out).evaluate g args = vec m (pick n v out) := by
  simp only [stage,Chain.evaluate,Chain.run,
    chainPrefix head (g := g) (a := a) (args := args) (n := n) (fun _ hi => every_at checks hi),
    vec_map,vec_get]
  rfl

def form (v : Values) (l : Terms ℕ ℤ) :=
  l.foldr (fun q b => ((v q.1).times q.2).add b) (Ball.literal 0)

def dotAt (m : ℕ) (f : Values) (l : Forms) (i : ℕ) :=
  form (get m f (Ball.literal 1)) (l i)

theorem via_form {c : Chain} {inputs : Inputs} {p : Array Power} {l : Forms}
    (chain : c.evaluate g inputs.read = vec m f)
    (checks : every (checkBall (dotAt m f l) y) 0 n = true) :
    values g inputs ⟨p,vec n l⟩ c = vec n y := by
  rw [values,chain,vec_map]
  refine Eq.trans ?_ (balls checks)
  simp only [linear,retrieve,vec_get]
  rfl

theorem via_inv {c : Chain} {inputs : Inputs} {p : Linear}
    (raw : values g inputs p c = vec n f)
    (checks : every (checkBall (fun i => Ball.inverse g (f i)) y) 0 n = true) :
    (values g inputs p c).map (Ball.inverse g) = vec n y := by
  rw [raw,vec_map,balls checks]

theorem read_vec (m : ℕ) (f : Values) :
    retrieve (vec m f) = get m f (Ball.literal 1) := by
  funext i
  rw [retrieve,vec_get]

theorem via_coefficients {c : Compiled} {inputs : Inputs}
    (num : values g inputs c.numerators c.powers = vec n x)
    (den : (values g inputs c.denom c.denomPowers).map (Ball.inverse g) = vec m y)
    (divs : c.divisors.evaluate g (get m y (Ball.literal 1)) = vec n h)
    (checks : every (checkBall (fun i => Ball.product g (x i) (h i)) f) 0 n = true) :
    coefficients g inputs c = vec n f := by
  simp only [coefficients,num,den,read_vec,divs,vec_zip,balls checks]

#print axioms chainPrefix
#print axioms stage_eq
#print axioms via_form
#print axioms via_inv
#print axioms via_coefficients
end Erdos1020.Slice.SignWitness.Replay
