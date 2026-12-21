import Erdos1020General.CodeProject

/-! The complete list of polynomials for a moment system. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains Parameters
variable {n m k i j r : ℕ} {z : Region}

/-- The extra 130 inequalities are literal signed columns with a constant. -/
def plusMinus (m r : ℕ) (z : Region) (i : ℕ) : List Poly :=
  let q := feeAt (fees (m+1) r z) i
  let c := rowAt (order (m+1) z) i
  [[([],q),(c,-1)],[([],q),(c,1)]]

def limitRows (m r : ℕ) (z : Region) :=
  if m+1 ≤ 4 then [] else (priority (marked z)).flatMap (plusMinus m r z)

def archive (m r : ℕ) (z : Region) :=
  let t := expanded (numeric (Wire.source m r) (Wire.area m r) z)
  eqRows.map t ++ baseRows.map t ++
    (if marked z then traceRows.map t else []) ++ limitRows m r z ++
    baseData.map t ++ (if marked z then traceData.map t else [])

theorem limitRows_eval (m r : ℕ) (z : Region) (f : Key → ℝ) :
    (limitRows m r z).map (Poly.val f) = bounds m r z f := by
  rw [limitRows,bounds]
  split
  · rfl
  rw [List.map_flatMap]
  congr 1
  funext i
  simp [Poly.val,plusMinus,word,coordinate,sub_eq_add_neg]

theorem limitRows_listed (m r : ℕ) (z : Region) :
    ∀ x ∈ limitRows m r z, Poly.Listed (order (m+1) z) x := by
  let xs := order (m+1) z
  have info := (checked (m+1) r z).unpack
  have emp : [] ∈ xs := List.mem_of_getElem? info.2.1
  intro x hx
  rw [limitRows] at hx
  split at hx
  · contradiction
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hx
  have lt : i < xs.length := by
    dsimp only [xs]
    rw [info.1]
    exact priority_valid z i hi
  have mem : rowAt xs i ∈ xs := by
    rw [rowAt,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_mem _
  simp only [plusMinus,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> intro e he <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he <;>
    rcases he with rfl|rfl
  all_goals first | exact ⟨_,emp,.refl _⟩ | exact ⟨_,mem,.refl _⟩

theorem archive_eval (m r : ℕ) (z : Region) (f : Key → ℝ) :
    (archive m r z).map (Poly.val f) = program m r z f := by
  simp only [archive,program,List.map_append,limitRows_eval]
  split <;> simp only [eqRows_scanned.evaluated,baseRows_scanned.evaluated,
    traceRows_scanned.evaluated,baseData_scanned.evaluated,traceData_scanned.evaluated,List.map_nil]

theorem archive_listed (m r : ℕ) (z : Region) :
    ∀ x ∈ archive m r z, Poly.Listed (order (m+1) z) x := by
  let s := numeric (Wire.source m r) (Wire.area m r) z
  have e := basic m z
  have t1 : ∀ x ∈ (if marked z then traceRows.map (expanded s) else []),
      Poly.Listed (order (m+1) z) x := by
    split
    · exact traceRows_scanned.listed (extra m ‹_›) s
    simp
  have t2 : ∀ x ∈ (if marked z then traceData.map (expanded s) else []),
      Poly.Listed (order (m+1) z) x := by
    split
    · exact traceData_scanned.listed (extra m ‹_›) s
    simp
  intro x hx
  simp only [archive,List.mem_append] at hx
  rcases hx with ((((h|h)|h)|h)|h)|h
  · exact eqRows_scanned.listed e s x h
  · exact baseRows_scanned.listed e s x h
  · exact t1 x h
  · exact limitRows_listed m r z x h
  · exact baseData_scanned.listed e s x h
  exact t2 x h

theorem archive_length (hm : 2 ≤ m) (hr : 3 ≤ r) (z : Region) :
    (archive m r z).length = height (m+1) z := by
  let v : Book ((m+1)*r-1) m r := ⟨fun _ => 0,fun _ _ => 0⟩
  have p : Wire.Space ((m+1)*r-1) m r := ⟨hm,hr,rfl⟩
  have h := congrArg List.length (archive_eval m r z v.get)
  rwa [List.length_map,program_eq p v,rowCount] at h

#print axioms limitRows_listed
#print axioms archive_eval
#print axioms archive_listed
#print axioms archive_length
end Erdos1020.Slice.Traces.Moments.Code
