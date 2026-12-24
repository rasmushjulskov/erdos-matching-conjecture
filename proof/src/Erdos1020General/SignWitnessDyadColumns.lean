import Erdos1020General.SignWitnessDyadChain
import Erdos1020General.SignWitnessDyadGram

/-! Specialize the column sums using indexed functions. In particular
the cost for uncertainty uses the actual norm after the Gram product. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad
open Erdos1020.Symbolic (Bunch Layout)

abbrev Columns := ℕ → List Bunch
variable {n m k : ℕ} {a : Columns} {v f : Values} {w : Weights}

def mass (u : ℕ → Mass) (is : List ℕ) :=
  is.foldr (fun i a => (u i).add a) Mass.zero

def gather (u : ℕ → Mass) (b : Values) (col : List Bunch) :=
  col.foldr (fun x a => ((mass u x.rows).times (b x.id)).add a) (Ball.literal 0)

def sumAt (k : ℕ) (w : Weights) (m : ℕ) (v : Values) (a : Columns) (i : ℕ) :=
  gather (get k (fun j => Mass.weigh 1 0 (w j)) Mass.zero)
    (get m v (Ball.literal 0)) (a i)

theorem column_eq (k : ℕ) (w : Weights) (m : ℕ) (v : Values) (a : Columns) (i : ℕ) :
    column ((vec k w).map (Mass.weigh 1 0)) (vec m v) (a i) = sumAt k w m v a i := by
  simp only [column,sumAt,gather,mass,Mass.collect,Mass.read,vec_map,vec_get]

theorem collected {ds : List ℕ} {h : Hints} {layout : Layout}
    (cols : layout.cols = vec n a) (grams : h.weights 1 0 ds = vec k w)
    (ok : every (checkBall (sumAt k w m v a) f) 0 n = true) :
    assemble ⟨1,0⟩ 0 ds h layout (vec m v) = part 0 n f := by
  rw [assemble]
  change layout.cols.toList.map
    (column ((h.weights 1 0 ds).map (Mass.weigh 1 0)) (vec m v)) = _
  rw [cols,grams,vec_list,← parts ok]
  simp only [part,List.map_map,Function.comp_def,column_eq]

theorem read_grams {ds : List ℕ} {raw : Stream} {q : Words} {m r : ℕ}
    (decoded : every (decodedOK (octet n raw) q) 0 (Binary.words ds) = true)
    (gram : (proposal ds q).weights 1 0 ds = vec k w) :
    (Binary.hints (.fixed m r) ds (bytes n raw)).weights 1 0 ds = vec k w := by
  rw [decode decoded,gram]

theorem read_fixed {z d r : ℕ} {payload : ByteArray} {ds : List ℕ} {layout : Layout}
    {c : Compiled} {caps : Array ℕ} {result : Erdos1020.Dyad.Score}
    (size : payload.size = Binary.extent (.fixed z r) ds)
    (coeff : coefficients ⟨1,0⟩ (Make.fixed ⟨1,0⟩ z r) c = vec m v)
    (cols : layout.cols = vec n a)
    (grams : (Binary.hints (.fixed z r) ds payload).weights 1 0 ds = vec k w)
    (ok : every (checkBall (sumAt k w m v a) f) 0 n = true)
    (bill : Score.final 1 0 d caps (part 0 n f) = result) :
    (Table.mk layout c ds d caps).read (.fixed z r) payload = result := by
  have room : (Spot.test ds d caps (.fixed z r)).room = true := by
    exact decide_eq_true (Or.inl rfl)
  simp only [Table.read,ite_eq_left size,Table.score,Spot.score,ite_eq_left room]
  simp only [Test.run,Spot.test,Spot.grid,Spot.factors,Spot.make,Nat.add_zero,coeff,
    collected cols grams ok,bill]

#print axioms column_eq
#print axioms collected
#print axioms read_grams
#print axioms read_fixed
end Erdos1020.Slice.SignWitness.Replay
