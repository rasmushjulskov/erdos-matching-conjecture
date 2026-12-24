import Erdos1020General.TriDegrees

/-! The degree-zero part of the certificate on the fifteen score types.
All data are computed from the score model and checked in the kernel. -/

set_option linter.unusedSectionVars false
namespace Erdos1020.Tri

/-- A row of score `x` accepts the smaller spare if `x ≥ 1`, the larger if `x ≥ 2`. -/
def gb (x : ℕ) (s : Bool) : Bool := if s then decide (2 ≤ x) else decide (1 ≤ x)
def hb (x : ℕ) : Bool := x == 3
/-- A test of three scores and of the two spares. -/
abbrev Fld := ℕ → ℕ → ℕ → Bool → Bool → Bool

structure MomV (A : Type) where
  (one g h gg gh hh same spare : A)
  (a2 a3 a4 b2 b4 b5 b6 c2 c3 c4 : A)
def MomV.map {A B : Type} (e : A → B) (m : MomV A) : MomV B :=
  ⟨e m.one, e m.g, e m.h, e m.gg, e m.gh, e m.hh, e m.same, e m.spare, e m.a2, e m.a3, e m.a4, e m.b2,
   e m.b4, e m.b5, e m.b6, e m.c2, e m.c3, e m.c4⟩

/-- The tests behind the means of the certificate. -/
def fam : MomV Fld where
  one _ _ _ _ _ := true
  g x _ _ u _ := gb x u
  h _ y _ _ _ := hb y
  gg x y _ u v := gb x u && gb y v
  gh x y _ u _ := gb x u && hb y
  hh _ y z _ _ := hb y && hb z
  same x _ _ u v := gb x u && gb x v
  spare x y _ u _ := gb x u && gb y u
  a2 x y _ u v := gb x u && gb y v && hb x
  a3 x y z u v := gb x u && gb y v && hb z
  a4 x y z u v := gb x u && gb y v && gb z u
  b2 x y _ u _ := gb x u && hb y && hb x
  b4 x y z u _ := gb x u && hb y && hb z
  b5 x y _ u v := gb x u && hb y && gb y v
  b6 x y z u v := gb x u && hb y && gb z v
  c2 x y z _ _ := hb y && hb z && hb x
  c3 _ y z _ v := hb y && hb z && gb y v
  c4 x y z u _ := hb y && hb z && gb x u

def bi (b : Bool) : ℤ := if b then 1 else 0
/-- Sum over the six orders of the rows and the two orders of the spares. -/
def six (f : Fld) (x y z : ℕ) (u v : Bool) : ℤ :=
  bi (f x y z u v) + bi (f x z y u v) + bi (f y x z u v) + bi (f y z x u v) + bi (f z x y u v) + bi (f z y x u v)
def tot (f : Fld) (x y z : ℕ) : ℤ := six f x y z false true + six f x y z true false

/-- Score types, sorted. The first is the lower-heavy one; the next three form the star face. -/
def types : List (ℕ × ℕ × ℕ) := [(0,3,3),(0,0,3),(1,1,3),(2,2,2),(0,0,0),(0,0,1),(0,0,2),(0,1,1),(0,1,2),
  (0,2,2),(1,1,1),(1,1,2),(1,2,2),(0,1,3),(0,2,3)]
def flags : List Bool := [true,false,false,false,true,true,true,true,true,true,true,true,true,true,true]
def tab (f : Fld) : List ℤ := types.map fun s => tot f s.1 s.2.1 s.2.2

def pz (l : List ℤ) : Pz := l
/-- Numerators over `12 - 8x` of the amount of the first type that balances each other type. -/
def bal : List Pz := List.zipWith (fun (g h : ℤ) => pz [5*(12-g) - 4*h, -2*(12-g) + 2*h])
  (tab fam.g).tail (tab fam.h).tail
def genv : List ℤ → List Pz
  | [] => []
  | a :: l => pz [12*a, -8*a] ::
      List.zipWith (fun (c : ℤ) (b : Pz) => pz [12*c, -8*c] + pz [a] * b) l bal

section
variable {A V Q : Type} [Neg A] [Add Q] (pr : A → V → V → Q) (w : Wt A) (m : MomV V)
def dif2 (c : A) (a b b' : V) (a' : V) : Q := pr c a b + pr (-c) a' b'
def cF0 : Q :=
  dif2 pr w.fgg m.g m.g m.g m.one + dif2 pr w.fgh m.g m.h m.h m.one +
  dif2 pr w.fhh m.h m.h m.h m.one + dif2 pr w.kgg m.g m.g m.gg m.one
def cF1 : Q :=
  dif2 pr w.kgh m.g m.h m.gh m.one + dif2 pr w.khh m.h m.h m.hh m.one +
  dif2 pr w.same m.g m.g m.same m.one + dif2 pr w.spare m.g m.g m.spare m.one
def cA : Q :=
  dif2 pr w.a1 m.gg m.g m.gg m.one + dif2 pr w.a2 m.gg m.h m.a2 m.one +
  dif2 pr w.a3 m.gg m.h m.a3 m.one + dif2 pr w.a4 m.gg m.g m.a4 m.one
def cB0 : Q :=
  dif2 pr w.b1 m.gh m.g m.gh m.one + dif2 pr w.b2 m.gh m.h m.b2 m.one +
  dif2 pr w.b3 m.gh m.h m.gh m.one
def cB1 : Q :=
  dif2 pr w.b4 m.gh m.h m.b4 m.one + dif2 pr w.b5 m.gh m.g m.b5 m.one +
  dif2 pr w.b6 m.gh m.g m.b6 m.one
def cC : Q :=
  dif2 pr w.c1 m.hh m.h m.hh m.one + dif2 pr w.c2 m.hh m.h m.c2 m.one +
  dif2 pr w.c3 m.hh m.g m.c3 m.one + dif2 pr w.c4 m.hh m.g m.c4 m.one
def cW0 : Q :=
  dif2 pr w.wggg m.gg m.g m.gg m.gg + dif2 pr w.wggh m.gg m.h m.gh m.gg +
  dif2 pr w.wghg m.gh m.g m.gg m.gh + dif2 pr w.wghh m.gh m.h m.gh m.gh
def cW1 : Q :=
  dif2 pr w.whgg m.gh m.g m.gh m.gh + dif2 pr w.whgh m.gh m.h m.hh m.gh +
  dif2 pr w.whhg m.hh m.g m.gh m.hh + dif2 pr w.whhh m.hh m.h m.hh m.hh
def cQ : Q :=
  dif2 pr w.q1 m.gg m.gg m.gg m.one + dif2 pr w.q2 m.gh m.gh m.gh m.one +
  dif2 pr w.q3 m.hh m.hh m.hh m.one
def cstV : Q := cF0 pr w m + cF1 pr w m + cA pr w m + cB0 pr w m + cB1 pr w m + cC pr w m + cW0 pr w m + cW1 pr w m + cQ pr w m
end

def wtz : Wt Pz := wts
def vec : MomV (Ve Pz) := fam.map fun f => (⟨genv (tab f)⟩ : Ve Pz)
def coneM : List (List Pz) := (cstV prV wtz vec).l
instance : DecidableEq Pz := inferInstanceAs (DecidableEq (List ℤ))
theorem cstV_l {w : Wt Pz} {m : MomV (Ve Pz)} {a b c d e f g h i : List (List Pz)}
    (ha : (cF0 prV w m).l = a) (hb : (cF1 prV w m).l = b) (hc : (cA prV w m).l = c)
    (hd : (cB0 prV w m).l = d) (he : (cB1 prV w m).l = e) (hf : (cC prV w m).l = f)
    (hg : (cW0 prV w m).l = g) (hh : (cW1 prV w m).l = h) (hi : (cQ prV w m).l = i) :
    (cstV prV w m).l =
      tadd (tadd (tadd (tadd (tadd (tadd (tadd (tadd a b) c) d) e) f) g) h) i := by
  subst ha hb hc hd he hf hg hh hi; rfl
/-- Every coefficient is nonnegative, and at least one on a flagged diagonal. -/
def okC (n : ℕ) (a b m : ℤ) : List Bool → List (List Pz) → Bool
  | f :: fs, (d :: r) :: M => seg (psd 1) n a b m [[if f then d + pz [-1] else d]] &&
      (r.all fun q => seg (psd 1) n a b m [[q]]) && okC n a b m fs M
  | [], [] => true
  | _, _ => false

/-- Order of three scores. -/
def six' (a b c x y z : ℕ) : Bool := (a == x && b == y && c == z) || (a == x && b == z && c == y) ||
  (a == y && b == x && c == z) || (a == y && b == z && c == x) || (a == z && b == x && c == y) ||
  (a == z && b == y && c == x)
def is (s : ℕ × ℕ × ℕ) (x y z : ℕ) : ℤ := bi (six' s.1 s.2.1 s.2.2 x y z)
def idot : List ℤ → List ℤ → ℤ
  | a :: u, b :: v => a*b + idot u v
  | _, _ => 0
/-- Three rows with these scores contain no matching. -/
def fine (x y z : ℕ) : Bool :=
  let q (a b c : ℕ) := !(decide (1 ≤ a) && decide (2 ≤ b) && decide (c = 3))
  q x y z && q x z y && q y x z && q y z x && q z x y && q z y x
def MomV.list {A : Type} (m : MomV A) : List A := [m.one, m.g, m.h, m.gg, m.gh, m.hh, m.same, m.spare,
  m.a2, m.a3, m.a4, m.b2, m.b4, m.b5, m.b6, m.c2, m.c3, m.c4]
def okS : Bool := (List.range 4).all fun x => (List.range 4).all fun y => (List.range 4).all fun z =>
  !(fine x y z) || fam.list.all fun f => idot (tab f) (types.map fun s => is s x y z) == tot f x y z

theorem bal_eq : bal = [pz [24,-8], pz [4,0], pz [0,0], pz [60,-24], pz [50,-20], pz [40,-16], pz [40,-16],
  pz [30,-12], pz [20,-8], pz [30,-12], pz [20,-8], pz [10,-4], pz [14,-4], pz [4,0]] := by rfl
#print axioms bal_eq
end Erdos1020.Tri
