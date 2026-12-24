import Erdos1020General.TriLow

/-! The two matrices in `x` and `D` that cover every degree from five on. -/

set_option linter.unusedSectionVars false
namespace Erdos1020.Tri

/-- Polynomials in `x` whose coefficients are polynomials in `D`. -/
abbrev Pzz := Po Pz
def F5 : List Pzz := [[[2]],[[2],[-1]],[[1],[1]],[[32]],[[15]],[[3436]],[[32086]],[[12802]]]
def lift2 (p : List ℤ) : Pzz := p.map fun c => ([c] : List ℤ)
def emb2 (w : Wt (List ℤ)) : Wt (Fr F5) := w.map fun p => ⟨lift2 p, []⟩
/-- `s` is the sign of `R = s/32`, and `m` replaces `mm`. -/
def c5 (s m : ℤ) : Sc (Fr F5) := ⟨1, ⟨[[1]],[1]⟩, ⟨[[0,1]],[]⟩, ⟨[[s]],[0,0,0,1]⟩, ⟨[[1,-1]],[]⟩,
  ⟨[[0,2],[-1]],[0,1]⟩, ⟨[[3,-1]],[0,1,0,0,1]⟩, ⟨[[3,-1],[-3,1]],[0,1,1,0,1]⟩, ⟨[[m]],[]⟩,
  ⟨[[1],[-1]],[0,0,1]⟩, ⟨[[0,2],[1],[-1]],[0,1,1]⟩, 0, 0,
  ⟨[[1]],[2,0,0,0,0,1]⟩, ⟨[[1]],[2,0,0,0,0,0,1]⟩, ⟨[[1]],[2,0,0,0,0,0,0,1]⟩⟩
def f5 : Fre (Fr F5) := ⟨0, 1, 1, 1⟩
def m5 (s m : ℤ) : List (List (Fr F5)) := mat (emb2 wts) (c5 s m) f5 0 0 0 0 0
end Erdos1020.Tri
