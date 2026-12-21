import Erdos1020General.SizeBin

/-! The nine states and two possible field weights on a deletion pair. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

inductive Tag where
  | p | o | g | t | w | v | d | h | q
  deriving DecidableEq, Repr

inductive Charge where
  | U | J
  deriving DecidableEq, Repr

def Charge.value (z : Charge) (m r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  match z with
  | .U => slack m r G H
  | .J => secondField r H

def Tag.lower : Tag → Bool
  | .o | .h | .q => true
  | _ => false

def Tag.choose (a : Tag) (X Y : Row n) := if a.lower then Y else X
def Tag.rank (a : Tag) (r : ℕ) := if a.lower then r-1 else r

def Tag.value (a : Tag) (m r : ℕ) (G : Family n) (H : Row n → ℝ) (X Y : Row n) : ℝ :=
  match a with
  | .p | .o => 1
  | .g => ind G X
  | .t => Score m r (ind G X) (H Y)
  | .w | .h => H Y
  | .v => ind G X-H Y
  | .d => 1-ind G X
  | .q => 1-H Y

def State.tag : Traces.State → Tag
  | .w => .w
  | .v => .v
  | .d => .d
  | .h => .h
  | .q => .q

theorem state_tag (s : Traces.State) (m r : ℕ) (G : Family n) (H : Row n → ℝ) :
    (State.tag s).value m r G H = s.mass G H := by cases s <;> rfl

theorem tag_select (s : Traces.State) (r : ℕ) (M T : Row n) (z : Zone) (X Y : Row n) :
    zoneWeight ((State.tag s).rank r) M T z ((State.tag s).choose X Y) =
      s.select r M T z X Y := by cases s <;> rfl

def Bounded (r : ℕ) (w : Row n → Row n → ℝ) (b : ℝ) :=
  ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r-1) X, |w X Y| ≤ b

theorem Tag.bounded (a : Tag) (p : Frame m r M T) (o : Pair (m+1) r G H) :
    Bounded r (a.value m r G H) 1 := by
  intro X hx Y hy
  have hr := p.hr
  have t := score_range p.hm (by omega : 2 ≤ r) (ind_range G X) (o.range Y)
  have f := flag_le o (by omega) hx hy
  have h := o.range Y
  have g := ind_range G X
  cases a <;> simp only [value] <;> apply abs_le.mpr <;> constructor <;> linarith

theorem Tag.rank_cases (a : Tag) (r : ℕ) : a.rank r = r ∨ a.rank r = r-1 := by
  unfold rank; split <;> simp

theorem Tag.marginal (a : Tag) (hn : r ≤ n) (f : Row n → ℝ) :
    JointAvg r (fun X Y => f (a.choose X Y)) = mean (a.rank r) f := by
  unfold rank choose
  cases a.lower
  · exact JointAvg.upper _ _
  exact JointAvg.lower hn _

def binWeight (a : Tag) (m r : ℕ) (G : Family n) (H : Row n → ℝ)
    (M T : Row n) (c : Fin n → ℝ) (d j : ℕ) (X Y : Row n) :=
  a.value m r G H X Y *
    (zoneWeight (a.rank r) M T (.fixed d) (a.choose X Y) * markValue M c (a.choose X Y)^j)

theorem Tag.bin_bound (a : Tag) (p : Frame m r M T) (o : Pair (m+1) r G H)
    {c : Fin n → ℝ} {C V : ℝ} (h : Limits r c C V) {d : ℕ} (hd : d ≤ 1) (j : ℕ) :
    Bounded r (binWeight a m r G H M T c d j) (4*C^j) := by
  intro X hx Y hy
  rw [binWeight,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (a.bounded p o X hx Y hy)).trans
    (p.zone_power (a.rank_cases _) hd h _ _)

theorem Charge.l2 (z : Charge) (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    JointAvg r (fun X _ => z.value m r G H X^2) ≤ 2^2 := by
  rw [JointAvg.upper]
  exact p.norm_fields o _ (by cases z <;> simp [value])

#print axioms state_tag
#print axioms tag_select
#print axioms Tag.bounded
#print axioms Tag.marginal
#print axioms Tag.bin_bound
#print axioms Charge.l2
end Erdos1020.Slice.Traces.Moments
