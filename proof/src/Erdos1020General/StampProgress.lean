import Erdos1020General.StampAfterLink

/-! Feed contiguous portions of the remaining list to the proof.
Indices stored in each portion are the original issued slots. Bounds
on the portion refer to the list after the three pilots and eight signs.
They count only the required statements, even across a run of omissions. -/
namespace Erdos1020.Stamp.Dispatch.Link
open Slice Dyad
variable {a b n d i : ℕ} {l : Atlas.Layouts} {ids : List ℕ}

theorem ordered (t : ℕ) : (pending t).Pairwise (· < ·) := by
  have p (a b : ℕ) : (interval a b).Pairwise (· < ·) := List.pairwise_lt_range' 1
  have q : extra.Pairwise (· < ·) :=
    ((List.pairwise_lt_range' 1).filter _).filter _
  simp only [pending,unfilled,List.pairwise_append]
  refine ⟨⟨⟨⟨p _ _,p _ _,?_⟩,p _ _,?_⟩,p _ _,?_⟩,q,?_⟩ <;>
    intro i hi j hj <;>
    simp only [List.mem_append,interval_spec,extra_spec,first] at hi hj <;> omega

def tailAt (n : ℕ) := (pending 8).drop n

def sliceAt (a n : ℕ) := (tailAt a).take n

def Segment (l : Atlas.Layouts) (a n : ℕ) : Prop :=
  Signed l issued (sliceAt a n)

theorem tail_size (n : ℕ) : (tailAt n).length = 4416 - n := by
  rw [tailAt,List.length_drop,after_eight]

theorem slice_size (h : a+n ≤ 4416) : (sliceAt a n).length = n := by
  rw [sliceAt,List.length_take,tail_size,Nat.min_eq_left (by omega)]

theorem slice_ordered (a n : ℕ) : (sliceAt a n).Pairwise (· < ·) :=
  (ordered 8).drop.take

theorem slice_split (a n : ℕ) : sliceAt a n ++ tailAt (a+n) = tailAt a := by
  unfold sliceAt tailAt
  rw [← List.drop_drop,List.take_append_drop]

theorem slice_add (a n d : ℕ) :
    sliceAt a (n+d) = sliceAt a n ++ sliceAt (a+n) d := by
  unfold sliceAt tailAt
  rw [List.take_add,List.drop_drop]

theorem Segment.read (e : sliceAt a n = ids) (p : Signed l issued ids) :
    Segment l a n := by
  unfold Segment
  rw [e]
  exact p

theorem Segment.dense (e : sliceAt a n = List.range' i (b-i))
    (p : Batch l issued i b) : Segment l a n :=
  Segment.read e p.signed

theorem Segment.join (h : Segment l a n) (k : Segment l (a+n) d) :
    Segment l a (n+d) :=
  Segment.read (slice_add a n d) (Signed.append h k)

theorem Segment.resume (p : Segment l a n) (s : Signed l issued (tailAt (a+n))) :
    Signed l issued (tailAt a) := by
  rw [← slice_split a n]
  exact Signed.append p s

theorem Segment.beginning (p : Segment l 0 n) (s : Signed l issued (tailAt n)) :
    Signed l issued (pending 8) := by
  have h := p.resume (by rw [Nat.zero_add]; exact s)
  simpa only [tailAt,List.drop_zero] using h

theorem Segment.whole (p : Segment l 0 4416) : Signed l issued (pending 8) := by
  refine p.beginning ?_
  rw [tailAt,List.drop_eq_nil_of_le (le_of_eq after_eight)]
  intro i hi
  simp at hi

theorem last_part : tailAt 4256 = extra := by
  have h : (unfilled 8).length = 4256 := by
    simp only [unfilled,interval,List.length_append,List.length_range',first]
    decide
  unfold tailAt pending
  rw [← h,List.drop_left]

theorem at_omissions : sliceAt 232 6 = [240,242,244,245,254,255] := by decide +kernel

#print axioms ordered
#print axioms tail_size
#print axioms slice_size
#print axioms slice_ordered
#print axioms Segment.dense
#print axioms Segment.join
#print axioms Segment.resume
#print axioms Segment.whole
#print axioms last_part
#print axioms at_omissions
end Erdos1020.Stamp.Dispatch.Link
