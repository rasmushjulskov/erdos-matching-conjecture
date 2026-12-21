import Erdos1020General.DyadRoster

/-! Real meanings of the packed dot products, including the factor of two below the diagonal. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Finset Slice.Certificate Slice.Traces.Moments Slice.Traces.Moments.Code
noncomputable section

namespace Hints

variable {g : Grid} (t : Site g) (d : ℕ)

def digitsOf (s d : ℕ) (l : Digits) :=
  l.filter fun x => decide (degree s x.1 ≤ d)

def value (t : Site g) (d : ℕ) (l : Digits) :=
  eval t.mon (digitsOf g.step d l)

def factor (t : Site g) (d : ℕ) (r : Array Digits) (i : ℕ) :=
  value t d (r[i]?.getD [])

def inner (t : Site g) (d : ℕ) (r : Array Digits) (n i j : ℕ) :=
  ∑ k ∈ range n, factor t d r (i*n+k) * factor t d r (j*n+k)

def piece (t : Site g) (d : ℕ) (r : Array Digits) (n i j : ℕ) :=
  let v := inner t d r n i j
  if j < i then v*2 else v

def block (t : Site g) (d : ℕ) (r : Array Digits) (n b : ℕ) :=
  (List.range b).flatMap fun i => (List.range (i+1)).map (piece t d r n i)

theorem digit_ok (l : Digits) : Rep t d (digit g.step d l) (value t d l) := by
  apply Rep.of_digits
  intro p hp
  exact of_decide_eq_true (List.mem_filter.mp hp).2

theorem read_ok (r : Array Digits) (i : ℕ) :
    Rep t d (read (r.map (digit g.step d)) i) (factor t d r i) := by
  unfold read factor
  rw [Array.getElem?_map]
  cases r[i]? with
  | none => exact digit_ok t d []
  | some l => exact digit_ok t d l

theorem sum_ok {f : ℕ → Packed} {a : ℕ → ℝ}
    (h : ∀ i, Rep t d (f i) (a i)) (l : List ℕ) :
    Rep t d (l.foldr (fun i z => (f i).add z) Packed.zero) (l.map a).sum := by
  induction l with
  | nil => exact Rep.zero _ _
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.foldr_cons]
    exact (h i).add ih

theorem dot_ok (room : g.step = 1 ∨ d+d < g.step) (r : Array Digits) (n i j : ℕ) :
    Rep t (d+d) (dot (r.map (digit g.step d)) n i j) (inner t d r n i j) := by
  have sum_list (f : ℕ → ℝ) (m : ℕ) :
      ∑ i ∈ range m, f i = ((List.range m).map f).sum := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,List.range_succ,ih]; simp
  rw [inner,sum_list]
  exact sum_ok t (d+d) (fun k => (read_ok t d r (i*n+k)).product
      (read_ok t d r (j*n+k)) room) (List.range n)

theorem weight_ok (room : g.step = 1 ∨ d+d < g.step) (r : Array Digits) (n i j : ℕ) :
    Rep t (d+d) (weight (r.map (digit g.step d)) n i j) (piece t d r n i j) := by
  simp only [piece,weight]
  split
  · simpa only [Int.cast_ofNat] using (dot_ok t d room r n i j).times 2
  exact dot_ok t d room r n i j

theorem lower_ok (room : g.step = 1 ∨ d+d < g.step) (r : Array Digits) (n b : ℕ) :
    List.Forall₂ (Rep t (d+d)) (lower (r.map (digit g.step d)) n b) (block t d r n b) := by
  unfold lower block
  generalize List.range b = l
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact Tape.concat (Tape.maps (weight_ok t d room r n i) _) ih

theorem block_length (r : Array Digits) (n b : ℕ) :
    (block t d r n b).length = tri b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [block,List.range_succ,List.flatMap_append,List.length_append,tri_step,← ih]
    simp [block]

theorem block_at (r : Array Digits) (n b i j : ℕ) (hi : i < b) (hj : j ≤ i) :
    (block t d r n b)[tri i+j]? = some (piece t d r n i j) := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : block t d r n (b+1) = block t d r n b ++
        (List.range (b+1)).map (piece t d r n b) := by
      simp only [block,@List.range_succ b,List.flatMap_append,List.flatMap_singleton]
    rw [step]
    rcases (show i ≤ b by omega).eq_or_lt with rfl|e
    · rw [List.getElem?_append_right (by rw [block_length]; omega),block_length,
        Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_range (by omega)]
      rfl
    have q := (List.getElem?_eq_some_iff.mp (ih e)).choose
    rw [List.getElem?_append_left q,ih e]

def realMatrix (t : Site g) (d : ℕ) (r : Array Digits) (n : ℕ) (i j : Fin n) :=
  factor t d r (i.val*n+j.val)

theorem piece_eq (r : Array Digits) (n : ℕ) (i j : Fin n) (h : j ≤ i) :
    piece t d r n i.val j.val = triangular (realMatrix t d r n) i j := by
  have e : inner t d r n i.val j.val = gram (realMatrix t d r n) i j := by
    rw [inner,← Fin.sum_univ_eq_sum_range]
    rfl
  simp only [piece,e,triangular,show j.val < i.val ↔ j < i from Iff.rfl]
  rcases h.eq_or_lt with rfl|lt
  · simp
  simp [lt,mul_comm]

end Hints
end

#print axioms Hints.digit_ok
#print axioms Hints.dot_ok
#print axioms Hints.lower_ok
#print axioms Hints.block_at
#print axioms Hints.piece_eq
end Erdos1020.Dyad
