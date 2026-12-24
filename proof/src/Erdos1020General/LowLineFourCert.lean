import Erdos1020General.LowLineCert
import Erdos1020General.LowLineFourLink
import Erdos1020General.LowLineFourScore

/-! The certificate of the low region on the line `m = 3`. The tables, their checks and
the input functions are those of the lines `m >= 4`. The columns, the multiplier bounds
and the blocks are those of the layout at the matching parameter three. -/

open Finset
namespace Erdos1020.LowLine.Four
open RankThree Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad
open Erdos1020.Domains Slice.SignWitness.Replay

variable {L : Table} {V : Charge} {r n u a b e f i j : ℕ} {s : ℝ} {pt : Point}

def weight (V : Charge) (i : ℕ) : ℕ := Bool.rec V.Q.bias (V.word i) (Nat.blt i 2062)
def size (V : Charge) (i : ℕ) : ℕ := Bool.rec 0 (V.dim i) (Nat.blt i 2062)

/-- The table and the weights as the data of the final sum. -/
def sheet (L : Table) (V : Charge) : Sheet where
  Z := L.Z
  Q := V.Q
  k := V.k
  mask := V.mask
  top := V.top
  cost := V.cost
  W := weight V
  A := L.A
  g := L.ag
  cap := cap

def roomOk (L : Table) (V : Charge) : Bool :=
  Nat.ble (602*(131072*((sheet L V).lanes*2^(sheet L V).k))) (sheet L V).all
noncomputable def blockOk (V : Charge) (o : ℕ) : Bool :=
  force (size V o) fun d => Nat.beq d 0 || (Nat.ble d 32 &&
    every (rowOk V.Q (weight V) o (2*d) fun i => V.fac (o+i)) 0 d)

/-- All checks on the weights of the line. -/
structure Good (V : Charge) (L : Table) : Prop where
  head : (sheet L V).ok = true
  room : roomOk L V = true
  bias : V.Q.fits V.Q.bias = true
  fits : every V.fitsOk 0 2062 = true
  blocks : every (blockOk V) 0 2062 = true
  walk : walk V.Q (weight V) (size V) 6 (shapes 4 .low) = true

/-- The charges of consecutive columns, kept apart so that modules can share the work. -/
noncomputable def spanOk (L : Table) (V : Charge) (i n a e b f : ℕ) : Bool :=
  (sheet L V).wideSpan columns n i a e b f
noncomputable def lastOk (L : Table) (V : Charge) (a e : ℕ) : Bool := (sheet L V).last columns a e

theorem fits_all (g : Good V L) (i : ℕ) : V.Q.fits (weight V i) = true := by
  unfold weight
  cases h : Nat.blt i 2062 with
  | false => exact g.bias
  | true => exact (every_at g.fits (Nat.blt_eq.mp h) : V.fitsOk i = true)

theorem weight_out (h : 2062 ≤ i) : weight V i = V.Q.bias := by
  have : Nat.blt i 2062 = false := by
    rw [Bool.eq_false_iff]; intro q; have := Nat.blt_eq.mp q; omega
  rw [weight,this]

theorem gram (g : Good V L) (s : ℝ) (o : ℕ) (h : size V o ≠ 0) :
    ∃ R, Represents (fun i => V.Q.value s (weight V i)) o (size V o) R := by
  have ho : o < 2062 := by
    by_contra q
    have : Nat.blt o 2062 = false := by
      rw [Bool.eq_false_iff]; intro e; exact q (Nat.blt_eq.mp e)
    exact h (by rw [size,this])
  have c := every_at g.blocks ho
  simp only [blockOk,force_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at c
  obtain ⟨c1,c2⟩ := c.resolve_left fun e => h (Nat.eq_of_beq_eq_true e)
  exact block (Sheet.ok_iff g.head).Q (by omega) (fits_all g) c2

/-- The charge collected before column `i`, at a fixed point and multiplier. -/
abbrev Upto (L : Table) (V : Charge) (s : ℝ) (pt : Point) (y : ℕ → ℝ) (i a e : ℕ) : Prop :=
  Sheet.Wide (sheet L V) columns s (fun i => Frac.eval pt (reversed Gate.bank)
    (coefficient Stamp.Archive.Low.layout.palette i)) y i a e

/-- Everything that is proved about the columns of the line, for all points at once. -/
def Total (L : Table) (V : Charge) (i a e : ℕ) : Prop :=
  ∀ (s : ℝ) (pt : Point) (y : ℕ → ℝ), 0 ≤ s → Good V L →
    (∀ i < 1105, Frame.Near L.Z s L.Z.bias L.Z.s1 (L.A i)
      (Frac.eval pt (reversed Gate.bank) (coefficient Stamp.Archive.Low.layout.palette i)) (L.ag i)) →
    (∀ j, |y j| ≤ cap j) → Upto L V s pt y i a e

theorem room_ok (g : Good V L) :
    602*(131072*((sheet L V).lanes*2^(sheet L V).k)) ≤ (sheet L V).all := Nat.le_of_ble_eq_true g.room

theorem Total.start (L : Table) (V : Charge) : Total L V 1 0 0 :=
  fun s _ y _ _ _ _ => Sheet.Wide.start (sheet L V) columns s _ y

theorem Total.next (t : Total L V i a e) (h : spanOk L V i n a e b f = true) (q : i+n = j) :
    Total L V j b f := by
  subst q
  exact fun s pt y hs g hp hy => Sheet.wide_span (Sheet.ok_iff g.head) (room_ok g) hs (fits_all g) hp hy
    (t s pt y hs g hp hy) h

/-- The statement is the body of `Stamp.Strict` for `m = 3`. -/
theorem certificate (hs : 0 ≤ s) (G : L.Good u)
    (g : Good V L) (t : Total L V 602 a e) (z : lastOk L V a e = true)
    (base : ∀ j < 5, Frame.Near L.Z s L.Z.bias L.Z.s1 (L.T (first (j+1)))
      (coord (target (exactInputs 3 r)) j) u)
    (one : ∀ j < 5, |coord (target (exactInputs 3 r)) j| ≤ 1) :
    ∃ w : Fin (height (3+1) .low) → ℝ,
    Factored (readAt w) 6 (shapes (3+1) .low) ∧
    ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area 3 r) .low : ℝ) ≤ y 4 →
    (∀ j < width .low, |y j| ≤ (Score.get (costs (Wire.area 3 r) .low) j : ℝ)) →
    weighted y (gathered (target (exactInputs 3 r)) (reversed Gate.bank)
      Stamp.Archive.FromFourLow.layout (readAt w)) < 0 := by
  have R := read (sheet L V) (fun i h => weight_out h) s
  refine ⟨fun i => (sheet L V).weight s i.val,?_,?_⟩
  · rw [R]
    exact walked (gram g s) _ _ g.walk
  · intro y y0 _ hy
    rw [R,scores]
    -- multipliers outside the layout do not matter
    let x : ℕ → ℝ := fun j => if j < 602 then y j else 0
    have hx : ∀ j, |x j| ≤ cap j := by
      intro j
      by_cases h : j < 602
      · simp only [x,h,ite_true]
        exact (hy j h).trans (by exact_mod_cast cap_ok r j)
      · simp only [x,h,ite_false,abs_zero]; positivity
    have C := fun i (hi : i < 1105) => Table.coefs (Table.powers G hs base one) G hs hi
    have T := t s _ x hs g (C) hx
    have := Sheet.wide_verdict (Sheet.ok_iff g.head) (room_ok g) hs (fits_all g) (C)
      (by simp [x,y0]) T z
    refine lt_of_eq_of_lt (sum_congr rfl fun j hj => ?_) this
    simp only [x,mem_range.mp hj,ite_true]

#print axioms certificate
end Erdos1020.LowLine.Four
