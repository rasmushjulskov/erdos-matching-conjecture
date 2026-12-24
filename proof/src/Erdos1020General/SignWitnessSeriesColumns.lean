import Erdos1020General.SignWitnessSeriesGram
import Erdos1020General.SignWitnessDyadFinal

/-! Recheck the after-cancellation norms once per row. Every column uses
those checked norms, including in the propagation of coefficient error. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad
open Erdos1020.Symbolic (Layout)

variable {n m k s d : ℕ} {a : Columns} {v f : Values} {w : Weights} {norms : Stream}

def normOK (s d : ℕ) (w : Weights) (norms : Stream) (i : ℕ) :=
  decide ((Mass.weigh s d (w i)).bound = norms i)

def masses (w : Weights) (norms : Stream) (i : ℕ) : Mass := ⟨w i,norms i⟩

set_option exponentiation.threshold 512 in
theorem norm_eq (e : every (normOK s d w norms) 0 k = true) :
    (vec k w).map (Mass.weigh s d) = vec k (masses w norms) := by
  rw [vec_map]
  apply vectors
  intro i hi
  have v : (Mass.weigh s d (w i)).bound = norms i := of_decide_eq_true (every_at e hi)
  rw [masses,← v]
  rfl

def sumAt (k : ℕ) (w : Weights) (norms : Stream) (m : ℕ) (v : Values) (a : Columns) (i : ℕ) :=
  gather (get k (masses w norms) Mass.zero) (get m v (Ball.literal 0)) (a i)

theorem column_eq (k : ℕ) (w : Weights) (norms : Stream) (m : ℕ) (v : Values)
    (a : Columns) (i : ℕ) :
    column (vec k (masses w norms)) (vec m v) (a i) = sumAt k w norms m v a i := by
  simp only [column,sumAt,gather,mass,Mass.collect,Mass.read,vec_get]

theorem collected {ds : List ℕ} {h : Hints} {layout : Layout} {g : Grid}
    (cols : layout.cols = vec n a) (grams : h.weights g.step d ds = vec k w)
    (norm : every (normOK g.step (d+d) w norms) 0 k = true)
    (ok : every (checkBall (sumAt k w norms m v a) f) 0 n = true) :
    assemble g d ds h layout (vec m v) = part 0 n f := by
  rw [assemble,cols,grams,norm_eq norm,vec_list,← parts ok]
  simp only [part,List.map_map,Function.comp_def,column_eq]

theorem read_spot {spot : Spot} {payload : ByteArray} {ds : List ℕ} {layout : Layout}
    {c : Compiled} {caps : Array ℕ} {result : Erdos1020.Dyad.Score}
    (size : payload.size = Binary.extent spot ds)
    (room : (spot.test ds d caps).room = true)
    (coeff : coefficients spot.grid (spot.make spot.grid) c = vec m v)
    (cols : layout.cols = vec n a)
    (grams : (Binary.hints spot ds payload).weights spot.grid.step spot.factors ds = vec k w)
    (norm : every (normOK spot.grid.step (spot.factors+spot.factors) w norms) 0 k = true)
    (ok : every (checkBall (sumAt k w norms m v a) f) 0 n = true)
    (bill : Score.final spot.grid.step (spot.factors+spot.factors+spot.grid.order)
      d caps (part 0 n f) = result) :
    (Table.mk layout c ds d caps).read spot payload = result := by
  simp only [Table.read,ite_eq_left size,Table.score,Spot.score,ite_eq_left room]
  simp only [Test.run,Spot.test,coeff,collected cols grams norm ok,bill]

#print axioms norm_eq
#print axioms column_eq
#print axioms collected
#print axioms read_spot
end Erdos1020.Slice.SignWitness.Replay.Series
