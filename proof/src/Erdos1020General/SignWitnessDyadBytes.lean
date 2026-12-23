import Erdos1020General.SignWitnessDyadIndex

/-! Check the exact ByteArray path of the point verifier. A byte lookup
reduces to a digit of a small literal. No string conversion or floating
point operation occurs in these proofs. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad

abbrev Words := ℕ → ℤ
abbrev Stream := ℕ → ℕ

def bytes (n : ℕ) (f : Stream) : ByteArray :=
  ⟨vec n (fun i => UInt8.ofNat (f i))⟩

def octet (n : ℕ) (f : Stream) (i : ℕ) := if i < n then f i % 256 else 0

theorem byte_size (n : ℕ) (f : Stream) : (bytes n f).size = n :=
  vec_size n (fun i => UInt8.ofNat (f i))

theorem byte_eq (n : ℕ) (f : Stream) (i : ℕ) :
    Binary.byte (bytes n f) i = octet n f i := by
  have e : (bytes n f)[i]? = (vec n (fun j => UInt8.ofNat (f j)))[i]? := by
    rw [getElem?_def,getElem?_def]
    rfl
  rw [Binary.byte,e,vec_get,get,octet]
  split <;> rfl

def mantissa (a : Stream) (i : ℕ) :=
  a i + 256*(a (i+1) + 256*(a (i+2) + 256*(a (i+3) +
    256*(a (i+4) + 256*(a (i+5)+256*(a (i+6)%16))))))

def roundedWord (a : Stream) (k b : ℕ) : ℤ :=
  let i := 1+8*k
  let m := a (i+7)
  let e := a (i+6)/16 + 16*(m%128)
  let v := mantissa a i + if e = 0 then 0 else 2^52
  let p := max e 1 + b
  let q := if p < 1075 then Binary.rounded v (1075-p) else v <<< (p-1075)
  if m < 128 then q else -(q:ℤ)

theorem integer_eq (n : ℕ) (f : Stream) (k b : ℕ) :
    Binary.integer (bytes n f) k 0 b 1 = roundedWord (octet n f) k b := by
  have e (i : ℕ) : Binary.mantissa (bytes n f) i = mantissa (octet n f) i := by
    unfold Binary.mantissa mantissa
    simp only [byte_eq]
  unfold Binary.integer roundedWord
  simp only [byte_eq,e,Nat.mul_zero,Nat.add_zero,Nat.mul_one]

def mono (v : ℤ) : Digits := if v = 0 then [] else [(0,v)]
def pos : List Binary.Index := [⟨0,0,1⟩]

theorem row_eq (a : ByteArray) (i n b : ℕ) :
    Binary.row a pos i n b = mono (Binary.integer a i 0 b 1) := by
  by_cases e : Binary.integer a i 0 b 1 = 0 <;> simp [Binary.row,pos,mono,e]

theorem positions (q : ℕ) : Binary.positions q 1 0 = pos := by
  simp [Binary.positions,pos,List.range_succ]

def matrices (w : Words) (i : ℕ) : List ℕ → List (Array Digits)
  | [] => []
  | n::ds => vec (n*n) (fun j => mono (w (i+j))) :: matrices w (i+n*n) ds

def proposal (ds : List ℕ) (w : Words) : Hints :=
  ⟨vec 6 (fun i => mono (w i)),matrices w 6 ds⟩

def decodedOK (f : Stream) (w : Words) (i : ℕ) :=
  decide (roundedWord f i (if i < 6 then 112 else 56) = w i)

def area (ds : List ℕ) := (ds.map fun n => n*n).sum

theorem blocks_eq {a : ByteArray} {i : ℕ} (start : 6 ≤ i) (w : Words) (ds : List ℕ)
    (e : ∀ j, i ≤ j → j < i+area ds → Binary.integer a j 0 56 1 = w j) :
    Binary.blocks a pos i ds = matrices w i ds := by
  induction ds generalizing i with
  | nil => rfl
  | cons n ds ih =>
    rw [Binary.blocks,matrices]
    simp only [show pos.length = 1 from rfl,Nat.mul_one]
    rw [ih (by omega) (by
      intro j low high
      apply e j (by omega)
      simp only [area,List.map_cons,List.sum_cons] at high ⊢
      omega)]
    congr 1
    apply vectors
    intro j hj
    rw [row_eq,e (i+j) (by omega) (by
      simp only [area,List.map_cons,List.sum_cons]
      omega)]

theorem decode {n m r : ℕ} {f : Stream} {w : Words} {ds : List ℕ}
    (h : every (decodedOK (octet n f) w) 0 (Binary.words ds) = true) :
    Binary.hints (.fixed m r) ds (bytes n f) = proposal ds w := by
  have atWord (j : ℕ) (hj : j < 6+area ds) :
      Binary.integer (bytes n f) j 0 (if j < 6 then 112 else 56) 1 = w j := by
    rw [integer_eq]
    exact of_decide_eq_true (every_at h hj)
  have matrix := blocks_eq (a := bytes n f) (i := 6) le_rfl w ds (by
    intro j low high
    simpa [not_lt.mpr low] using atWord j high)
  simp only [Binary.hints,Spot.grid,Spot.factors,positions,
    show pos.length = 1 from rfl,Nat.mul_one,matrix,proposal]
  congr 1
  apply vectors
  intro j hj
  rw [row_eq]
  simpa only [hj,ite_true] using congrArg mono (atWord j (by omega))

#print axioms byte_eq
#print axioms integer_eq
#print axioms blocks_eq
#print axioms decode
end Erdos1020.Slice.SignWitness.Replay
