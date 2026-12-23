import Erdos1020General.SignWitnessData

/-! Split both expensive computations at arbitrary boundaries. The joining
lemmas force consecutive blocks, the true triangular offsets, a single
variance residual, and coverage of the entire fee vector. -/

namespace Erdos1020.Slice.SignWitness
open Certificate Erdos1020.Domains Traces.Moments

theorem factors_append {w : ℕ → Z} {o : ℕ} {u v : List ℕ} {a b : List Factor}
    (x : factors w o u a = true) (y : factors w (o+extent u) v b = true) :
    factors w o (u++v) (a++b) = true := by
  induction u generalizing o a with
  | nil =>
    cases a with
    | nil => simpa [extent] using y
    | cons => simp [factors] at x
  | cons n u ih =>
    cases a with
    | nil => simp [factors] at x
    | cons R a =>
      rw [factors,Bool.and_eq_true] at x
      rw [List.cons_append,List.cons_append,factors,Bool.and_eq_true]
      rw [extent,← add_assoc] at y
      exact ⟨x.1,ih x.2 y⟩

theorem scan_append (f : ℕ → ℕ → Col → Z) (o : ℕ) (a : Table) (b c : List ℕ) :
    (scan f o a (b++c)).val =
      (scan f o a b).val + (scan f (o+b.length) (a.drop b.length) c).val := by
  induction b generalizing o a with
  | nil => simp [scan]
  | cons x b ih =>
    rw [List.cons_append,scan,scan,Z.val_add,Z.val_add,ih,List.drop_tail,List.length_cons,
      show o+1+b.length = o+(b.length+1) by omega,add_assoc (G := ℝ)]

theorem same_iff (a b : Z) : a.same b = true ↔ a.val = b.val := by
  refine ⟨Z.eq_val,fun h => ?_⟩
  rw [Z.val,Z.val,sub_eq_sub_iff_add_eq_add] at h
  rw [Z.same,beq_iff_eq]
  exact_mod_cast h

namespace Data
variable {d : Data} {k r i n m : ℕ} {z : Region}

def gramPart (d : Data) (k : ℕ) (z : Region) (i n : ℕ) : Bool :=
  let ds := shapes k z
  factors d.w (6+extent (ds.take i)) ((ds.drop i).take n) ((d.rs.drop i).take n)

theorem gramJoin (a : d.gramPart k z i n = true) (b : d.gramPart k z (i+n) m = true) :
    d.gramPart k z i (n+m) = true := by
  simp only [gramPart] at a b ⊢
  rw [List.take_add,List.take_add,List.drop_drop,List.drop_drop]
  rw [List.take_add,extent_append,← add_assoc] at b
  exact factors_append a b

theorem gramAll (h : d.gramPart k z 0 n = true) (s : (shapes k z).length ≤ n)
    (t : d.rs.length ≤ n) : d.gramOK k z = true := by
  simpa only [gramOK,gramPart,List.take_zero,List.drop_zero,List.take_of_length_le s,
    List.take_of_length_le t,extent,add_zero] using h

def segment (d : Data) (k r : ℕ) (z : Region) (i n : ℕ) : Z :=
  let h := height k z
  scan (charge h d.w (divisor k r z) (residual h d.w (atCol d.a 4))) i
    (d.a.drop i) (((fees k r z).drop i).take n)

theorem join {x y t : Z}
    (a : (d.segment k r z i n).same x = true)
    (b : (d.segment k r z (i+n) m).same y = true)
    (s : i+n ≤ width z) (u : (x.add y).same t = true) :
    (d.segment k r z i (n+m)).same t = true := by
  have len : n ≤ ((fees k r z).drop i).length := by rw [List.length_drop,fees_len]; omega
  simp only [segment,same_iff,Z.val_add] at a b u ⊢
  rw [List.take_add,scan_append,List.length_take_of_le len,List.drop_drop,List.drop_drop,a,b,u]

/-- Keep the two endpoint equalities explicit so elaboration never has
to unfold a large segment while unifying natural numbers. -/
theorem stitch {x y t : Z} {j count : ℕ}
    (a : (d.segment k r z i n).same x = true)
    (b : (d.segment k r z j m).same y = true)
    (e : i+n = j) (f : n+m = count) (s : j ≤ width z) (u : (x.add y).same t = true) :
    (d.segment k r z i count).same t = true := by
  subst j count
  exact join a b s u

theorem all {t : Z} (h : (d.segment k r z 0 n).same t = true) (s : width z ≤ n) :
    (d.total k r z).same t = true := by
  have len : (fees k r z).length ≤ n := (fees_len k r z).le.trans s
  simpa only [total,upper,segment,List.drop_zero,List.take_of_length_le len] using h

#print axioms gramJoin
#print axioms gramAll
#print axioms join
#print axioms stitch
#print axioms all
end Data
end Erdos1020.Slice.SignWitness
