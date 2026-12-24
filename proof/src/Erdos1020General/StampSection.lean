import Erdos1020General.StampNeutral

/-! Address a contiguous part of the virtual equations before assigning
a specific matrix of coefficients. -/

namespace Erdos1020.Stamp.Common
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {a : Wire.Area} {z : Region} {s : Wire.Vars} {f : Key → ℝ} {i j n : ℕ}

noncomputable section

def extra (a : Wire.Area) := if (sample a).1+1 ≤ 4 then 0 else 130

def offset (a : Wire.Area) (z : Region) := 16 + (if marked z then 218 else 0) + extra a

def front (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :=
  (eqRows ++ Code.baseRows).map (Code.run s a z f)

def markedRows (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :=
  if marked z then traceRows.map (Code.run s a z f) else []

def tailRows (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :=
  if marked z then traceData.map (Code.run s a z f) else []

theorem twice {α : Type} (l : List α) (g h : α → ℝ) :
    (l.flatMap fun i => [g i,h i]).length = l.length * 2 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    simp only [List.length_cons,List.length_nil]
    omega

theorem bounds_length (a : Wire.Area) (z : Region) (f : Key → ℝ) :
    (bounds (sample a).1 (sample a).2 z f).length = extra a := by
  unfold bounds extra
  split
  · rfl
  rw [twice,priority_size]

theorem front_length (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :
    (front a z s f).length = 16 := by rw [front,List.length_map,prefix_len]

theorem unfold_rows (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :
    virtual a z s f =
      (front a z s f ++ markedRows a z s f ++ bounds (sample a).1 (sample a).2 z f) ++
      (baseData.map (Code.run s a z f) ++ tailRows a z s f) := by
  simp only [virtual,front,markedRows,tailRows,List.map_append,List.append_assoc]

theorem first (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :
    (virtual a z s f).take 16 = front a z s f := by
  simp only [unfold_rows,List.append_assoc]
  exact List.take_left' (front_length a z s f)

theorem central (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :
    (virtual a z s f).drop (offset a z) =
    baseData.map (Code.run s a z f) ++ tailRows a z s f := by
  rw [unfold_rows]
  apply List.drop_left'
  simp only [List.length_append,front_length,bounds_length,offset,markedRows]
  split <;> simp only [List.length_map,middle_len,List.length_nil]

theorem core (a : Wire.Area) (z : Region) (s : Wire.Vars) (f : Key → ℝ) :
    ((virtual a z s f).drop (offset a z)).take 2046 =
    baseData.map (Code.run s a z f) := by
  rw [central]
  exact List.take_left' (by rw [List.length_map,base_len])

theorem last (a : Wire.Area) (hz : marked z = true) (s : Wire.Vars) (f : Key → ℝ) :
    (virtual a z s f).drop (offset a z + 2046) = traceData.map (Code.run s a z f) := by
  rw [← List.drop_drop,central,List.drop_left' (by rw [List.length_map,base_len])]
  simp only [tailRows,hz,↓reduceIte]

theorem second (a : Wire.Area) (hz : marked z = true) (s : Wire.Vars) (f : Key → ℝ) :
    ((virtual a z s f).drop 16).take 218 = traceRows.map (Code.run s a z f) := by
  simp only [unfold_rows,List.append_assoc,List.drop_left' (front_length a z s f),
    markedRows,hz,↓reduceIte]
  exact List.take_left' (by rw [List.length_map,middle_len])

def EqualPart (a : Wire.Area) (z : Region) (i : ℕ) (b : Wire.Area) (v : Region) (j n : ℕ) :=
  ∀ (s : Wire.Vars) (f : Key → ℝ),
    ((virtual a z s f).drop i).take n = ((virtual b v s f).drop j).take n

theorem initial_part (a : Wire.Area) (hz : marked z = true) :
    EqualPart .grid .low 0 a z 0 16 := by
  intro s f
  simp only [List.drop_zero,first,front]
  exact fixed_group s a hz f prefix_ok

theorem shared_part (a : Wire.Area) (hz : marked z = true) :
    EqualPart .grid .low 146 a z (offset a z) 2028 := by
  intro s f
  change (((virtual .grid .low s f).drop (offset .grid .low)).take 2028) = _
  have aux (b : Wire.Area) (v : Region) :
      ((virtual b v s f).drop (offset b v)).take 2028 =
      (baseData.take 2028).map (Code.run s b v f) := by
    have e := congrArg (List.take 2028) (core b v s f)
    simpa only [List.take_take,show min 2028 2046 = 2028 from rfl,List.map_take] using e
  rw [aux,aux]
  exact fixed_group s a hz f core_ok

end

#print axioms core
#print axioms last
#print axioms second
#print axioms initial_part
#print axioms shared_part
end Erdos1020.Stamp.Common
