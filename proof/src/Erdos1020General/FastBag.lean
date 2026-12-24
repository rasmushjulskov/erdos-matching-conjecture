import Erdos1020General.FastGround

/-! Authenticate every coefficient by its original address. Equal cardinalities exclude missing cells. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

abbrev Source := List (List (ℕ × ℤ))
abbrev Ticket := ℕ × ℕ × ℤ
abbrev Batch := List (List Ticket)
abbrev Cell := ℕ × ℕ × ℤ

/-- Tickets name the original column, position in that column, and signed numerator. -/
def material (m D : ℕ) (z : Region) (l : List Ticket) : Maybe :=
  some (l.map fun u => (sorted (wordAt (m+1) z u.1), (u.2.2:ℚ)/D))

def delivers (m r : ℕ) (z : Region) (D i : ℕ) (l : Batch) : Prop :=
  ((rows m r z).drop i).take l.length = l.map (material m D z)

def flatAt (i : ℕ) (l : Batch) : List Cell :=
  (l.zipIdx i).flatMap fun t => t.1.map fun u => (t.2,u.1,u.2.2)

def unpack (c : Source) : List Cell :=
  c.zipIdx.flatMap fun t => t.1.map fun u => (u.1,t.2,u.2)

def matchesAt (a : Source) (i : ℕ) (q : Ticket) : Bool :=
  decide (a[q.1]?.bind (fun c => c[q.2.1]?) = some (i,q.2.2))

def fits (a : Source) (i : ℕ) (l : Batch) : Bool :=
  (l.zipIdx i).all fun t => decide (t.1.map Prod.fst).Nodup && t.1.all (matchesAt a t.2)

def mass (l : Batch) := (l.map List.length).sum

theorem delivers.join {D : ℕ} {l t : Batch}
    (a : delivers m r z D i l) (b : delivers m r z D j t) (h : i+l.length = j) :
    delivers m r z D i (l++t) := by
  subst j
  unfold delivers at *
  rw [List.length_append,List.take_add,List.drop_drop,a,b,List.map_append]

theorem fits_join {c : Source} {l t : Batch}
    (a : fits c i l = true) (b : fits c j t = true) (h : i+l.length = j) :
    fits c i (l++t) = true := by
  unfold fits at *
  simp only [List.zipIdx_append,List.all_append,h,a,b,Bool.and_true]

theorem found {a : Source} {u : Ticket} (ok : matchesAt a i u = true) :
    (i,u.1,u.2.2) ∈ unpack a := by
  obtain ⟨col,hc,e⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true ok)
  exact List.mem_flatMap.mpr ⟨(col,u.1),List.mem_zipIdx_iff_getElem?.mpr hc,
    List.mem_map.mpr ⟨(i,u.2.2),List.mem_of_getElem? e,rfl⟩⟩

theorem subset {a : Source} {l : Batch} (h : fits a i l = true) :
    flatAt i l ⊆ unpack a := by
  intro t ht
  obtain ⟨⟨v,j⟩,hj,e⟩ := List.mem_flatMap.mp ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp e
  unfold fits at h
  have b := List.all_eq_true.mp h _ hj
  rw [Bool.and_eq_true] at b
  exact found (u := u) (i := j) (List.all_eq_true.mp b.2 _ hu)

theorem flat_bound {l : Batch} {q : Cell} (h : q ∈ flatAt i l) : i ≤ q.1 := by
  obtain ⟨⟨t,j⟩,hj,e⟩ := List.mem_flatMap.mp h
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp e
  exact (List.mem_zipIdx hj).1

theorem unique {a : Source} {l : Batch} (h : fits a i l = true) : (flatAt i l).Nodup := by
  induction l generalizing i with
  | nil => simp [flatAt]
  | cons t l ih =>
    rw [fits,List.zipIdx_cons,List.all_cons,Bool.and_eq_true] at h
    have hh := h.1
    rw [Bool.and_eq_true] at hh
    have nd : (t.map Prod.fst).Nodup := of_decide_eq_true hh.1
    rw [flatAt,List.zipIdx_cons,List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih h.2,?_⟩
    · apply List.Nodup.of_map (fun v : Cell => v.2.1)
      simpa only [List.map_map,Function.comp_def] using nd
    intro q hq b hq' he
    subst b
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq
    exact (Nat.not_succ_le_self i) (flat_bound (i := i+1) (l := l) (q := (i,u.1,u.2.2)) hq')

theorem mass_ok (l : Batch) : (flatAt i l).length = mass l := by
  induction l generalizing i with
  | nil => rfl
  | cons t l ih =>
    rw [flatAt,List.zipIdx_cons,List.flatMap_cons,List.length_append,List.length_map]
    change t.length + (flatAt (i+1) l).length = _
    rw [ih]
    simp [mass]

theorem permutation {a : Source} {l : Batch} (h : fits a 0 l = true)
    (e : mass l = (unpack a).length) : (flatAt 0 l).Perm (unpack a) :=
  ((unique h).subperm (subset h)).perm_of_length_le (by rw [mass_ok,e])

#print axioms delivers.join
#print axioms fits_join
#print axioms found
#print axioms subset
#print axioms unique
#print axioms permutation
end Erdos1020.Pocket.Fast
