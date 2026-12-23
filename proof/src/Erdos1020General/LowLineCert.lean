import Erdos1020General.LowLineTable
import Erdos1020General.LowLineLink
import Erdos1020General.LowLineInputs

/-! One finite list of integer checks gives the certificate of the low region at
every point of a line. The conclusion is the body of `Stamp.Strict`. -/

open Finset
namespace Erdos1020.LowLine
open RankThree Symbolic Slice.Parameters Slice.Certificate Slice.Traces.Moments Dyad
open Erdos1020.Domains Slice.SignWitness.Replay

/-- The weights of a line with their Gram factors. -/
structure Charge where
  Q : Load
  k : ℕ
  mask : ℕ
  top : ℕ
  cost : ℕ
  word : ℕ → ℕ          -- weights
  dim : ℕ → ℕ           -- size of the Gram block that starts at an index
  fac : ℕ → ℕ           -- rows of all factors, the row `i` of block `o` at `o+i`

variable {L : Table} {V : Charge} {m r n u a b e f i j : ℕ} {s : ℝ} {pt : Point}

def Charge.weight (V : Charge) (i : ℕ) : ℕ := Bool.rec V.Q.bias (V.word i) (Nat.blt i 2192)
def Charge.size (V : Charge) (i : ℕ) : ℕ := Bool.rec 0 (V.dim i) (Nat.blt i 2192)

/-- The table and the weights as the data of the final sum. -/
def sheet (L : Table) (V : Charge) : Sheet where
  Z := L.Z
  Q := V.Q
  k := V.k
  mask := V.mask
  top := V.top
  cost := V.cost
  W := V.weight
  A := L.A
  g := L.ag
  cap := cap

def Charge.fitsOk (V : Charge) (i : ℕ) : Bool := V.Q.fits (V.word i)
noncomputable def Charge.blockOk (V : Charge) (o : ℕ) : Bool :=
  force (V.size o) fun d => Nat.beq d 0 || (Nat.ble d 32 &&
    every (rowOk V.Q V.weight o (2*d) fun i => V.fac (o+i)) 0 d)

/-- All checks on the weights of a line. -/
structure Charge.Good (V : Charge) (L : Table) : Prop where
  head : (sheet L V).ok = true
  bias : V.Q.fits V.Q.bias = true
  fits : every V.fitsOk 0 2192 = true
  blocks : every V.blockOk 0 2192 = true
  walk : walk V.Q V.weight V.size 6 (shapes 5 .low) = true

/-- The charges of consecutive columns, kept apart so that modules can share the work. -/
noncomputable def spanOk (L : Table) (V : Charge) (i n a e b f : ℕ) : Bool :=
  (sheet L V).span columns n i a e b f
noncomputable def lastOk (L : Table) (V : Charge) (a e : ℕ) : Bool := (sheet L V).last columns a e

theorem fits_all (g : V.Good L) (i : ℕ) : V.Q.fits (V.weight i) = true := by
  unfold Charge.weight
  cases h : Nat.blt i 2192 with
  | false => exact g.bias
  | true => exact (every_at g.fits (Nat.blt_eq.mp h) : V.fitsOk i = true)

theorem weight_out (h : 2192 ≤ i) : V.weight i = V.Q.bias := by
  have : Nat.blt i 2192 = false := by
    rw [Bool.eq_false_iff]; intro q; have := Nat.blt_eq.mp q; omega
  rw [Charge.weight,this]

theorem gram (g : V.Good L) (s : ℝ) (o : ℕ) (h : V.size o ≠ 0) :
    ∃ R, Represents (fun i => V.Q.value s (V.weight i)) o (V.size o) R := by
  have ho : o < 2192 := by
    by_contra q
    have : Nat.blt o 2192 = false := by
      rw [Bool.eq_false_iff]; intro e; exact q (Nat.blt_eq.mp e)
    exact h (by rw [Charge.size,this])
  have c := every_at g.blocks ho
  simp only [Charge.blockOk,force_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at c
  obtain ⟨c1,c2⟩ := c.resolve_left fun e => h (Nat.eq_of_beq_eq_true e)
  exact block (Sheet.ok_iff g.head).Q (by omega) (fits_all g) c2

/-- The charge collected before column `i`, at a fixed point and multiplier. -/
abbrev Upto (L : Table) (V : Charge) (s : ℝ) (pt : Point) (y : ℕ → ℝ) (i a e : ℕ) : Prop :=
  Sheet.Charge (sheet L V) columns s (fun i => Frac.eval pt (reversed Gate.bank)
    (coefficient Stamp.Archive.Low.layout.palette i)) y i a e

/-- Everything that is proved about the columns of a line, for all points at once. -/
def Total (L : Table) (V : Charge) (i a e : ℕ) : Prop :=
  ∀ (s : ℝ) (pt : Point) (y : ℕ → ℝ), 0 ≤ s → (∀ i, V.Q.fits (V.weight i) = true) →
    Sheet.Ok (sheet L V) → (∀ i < 1105, Frame.Near L.Z s L.Z.bias L.Z.s1 (L.A i)
      (Frac.eval pt (reversed Gate.bank) (coefficient Stamp.Archive.Low.layout.palette i)) (L.ag i)) →
    (∀ j, |y j| ≤ cap j) → Upto L V s pt y i a e

theorem Total.start (L : Table) (V : Charge) : Total L V 1 0 0 :=
  fun s _ y _ _ _ _ _ => Sheet.Charge.start (sheet L V) columns s _ y

theorem Total.next (t : Total L V i a e) (h : spanOk L V i n a e b f = true) (q : i+n = j) :
    Total L V j b f := by
  subst q
  exact fun s pt y hs hw o hp hy => Sheet.span_sound o hs hw hp hy (t s pt y hs hw o hp hy) h

theorem certificate (hm : 4 ≤ m) (corner : ¬ (24 ≤ m ∧ 24 ≤ r)) (hs : 0 ≤ s) (G : L.Good u)
    (g : V.Good L) (t : Total L V 602 a e) (z : lastOk L V a e = true)
    (base : ∀ j < 5, Frame.Near L.Z s L.Z.bias L.Z.s1 (L.T (first (j+1)))
      (coord (target (exactInputs m r)) j) u)
    (one : ∀ j < 5, |coord (target (exactInputs m r)) j| ≤ 1) :
    ∃ w : Fin (height (m+1) .low) → ℝ,
    Factored (readAt w) 6 (shapes (m+1) .low) ∧
    ∀ y : ℕ → ℝ, y 0 = 1 → 1/(denominator (Wire.area m r) .low : ℝ) ≤ y 4 →
    (∀ j < width .low, |y j| ≤ (Score.get (costs (Wire.area m r) .low) j : ℝ)) →
    weighted y (gathered (target (exactInputs m r)) (reversed Gate.bank)
      Stamp.Archive.Low.layout (readAt w)) < 0 := by
  have R := read hm (sheet L V) (fun i h => weight_out h) s
  refine ⟨fun i => (sheet L V).weight s i.val,?_,?_⟩
  · rw [R,shapes_eq hm]
    exact walked (gram g s) _ _ g.walk
  · intro y y0 _ hy
    rw [R,scores]
    -- multipliers outside the layout do not matter
    let x : ℕ → ℝ := fun j => if j < 602 then y j else 0
    have hx : ∀ j, |x j| ≤ cap j := by
      intro j
      by_cases h : j < 602
      · simp only [x,h,ite_true]
        exact (hy j h).trans (by exact_mod_cast cap_ok hm corner j)
      · simp only [x,h,ite_false,abs_zero]; positivity
    have o := Sheet.ok_iff g.head
    have C := fun i (hi : i < 1105) => Table.coefs (Table.powers G hs base one) G hs hi
    have T := t s _ x hs (fits_all g) o (C) hx
    have := Sheet.verdict o hs (fits_all g) (C) (by simp [x,y0]) T z
    refine lt_of_eq_of_lt (sum_congr rfl fun j hj => ?_) this
    simp only [x,mem_range.mp hj,ite_true]

#print axioms certificate
end Erdos1020.LowLine
