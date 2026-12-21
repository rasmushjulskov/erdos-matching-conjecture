import Erdos1020General.RuleBorder

/-! Moment evaluation on the whole slice, the two normalized counts and the remainder. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

def Sample.expr (u : Setup n m r) (a : Tag) (X Y : Row n) : Sample → ℝ
  | .raw p => monomial u.c p (a.choose X Y)
  | .field t p => t.value m r u.G u.H X * monomial u.c p (a.choose X Y)
  | .square t w => t.value m r u.G u.H X * w.value m r u.G u.H X

theorem read_sample (u : Setup n m r) (a : Tag) (s : Sample) :
    u.book.get (.moment a s) =
      JointAvg r (fun X Y => a.value m r u.G u.H X Y * s.expr u a X Y) := by
  cases s <;> rfl

theorem read_bin (u : Setup n m r) (a : Tag) (d j : ℕ) (s : Sample) :
    u.book.bin a d j s = JointAvg r (fun X Y =>
      zoneWeight (a.rank r) u.M u.T (.fixed d) (a.choose X Y) *
        (a.value m r u.G u.H X Y * (markValue u.M u.c (a.choose X Y)^j*s.expr u a X Y))) := by
  have e : u.book.bin a d j s = JointAvg r (fun X Y =>
      binWeight a m r u.G u.H u.M u.T u.c d j X Y * s.expr u a X Y) := by
    cases s <;> rfl
  rw [e]
  refine JointAvg.congr fun X _ Y _ => ?_
  unfold binWeight
  ring

def Book.part (v : Book n m r) (a : Tag) (t : Zone) (j : ℕ) (s : Sample) : ℝ :=
  match t with
  | .whole => v.get (.moment a s)
  | .fixed d => v.bin a d j s
  | .other =>
      v.get (.moment a s) -
        (if a.lower then lowerFail (m+1) r else failure (m+1) r) * v.bin a 0 0 s -
        (if a.lower then feeLow m r else lowerFail (m+1) r) * v.bin a 1 0 s

def chosen (u : Setup n m r) (t : Zone) (X : Row n) : ℝ :=
  match t with
  | .fixed _ => markValue u.M u.c X
  | _ => 1

theorem Admissible.remainder (h : Admissible u z) (a : Tag) (f : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => zoneWeight (a.rank r) u.M u.T .other (a.choose X Y) * f X Y) =
      JointAvg r f -
        (if a.lower then lowerFail (m+1) r else failure (m+1) r) *
          JointAvg r (fun X Y => zoneWeight (a.rank r) u.M u.T (.fixed 0) (a.choose X Y) * f X Y) -
        (if a.lower then feeLow m r else lowerFail (m+1) r) *
          JointAvg r (fun X Y => zoneWeight (a.rank r) u.M u.T (.fixed 1) (a.choose X Y) * f X Y) := by
  unfold Tag.rank Tag.choose
  cases a.lower
  · simp only [Bool.false_eq_true,↓reduceIte,h.frame.other_upper,h.frame.fixed_upper (Nat.zero_le 1),
      h.frame.fixed_upper le_rfl]
  simp only [↓reduceIte,h.frame.other_lower,h.frame.fixed_lower (Nat.zero_le 1),
    h.frame.fixed_lower le_rfl]

theorem Admissible.read_part (h : Admissible u z) (a : Tag) (t : Zone) (j : ℕ) (s : Sample) :
    u.book.part a t j s = JointAvg r (fun X Y =>
      zoneWeight (a.rank r) u.M u.T t (a.choose X Y) *
        (a.value m r u.G u.H X Y * (chosen u t (a.choose X Y)^j*s.expr u a X Y))) := by
  cases t with
  | whole => simp only [Book.part,read_sample,zoneWeight,chosen,one_pow,one_mul]
  | fixed d => exact read_bin u a d j s
  | other =>
    simp only [Book.part,read_sample,read_bin,chosen,one_pow,one_mul,pow_zero]
    exact (h.remainder a (fun X Y => a.value m r u.G u.H X Y * s.expr u a X Y)).symm

def Setup.densityOf (u : Setup n m r) (a : Traces.State) (t : Zone) (X Y : Row n) :=
  a.select r u.M u.T t X Y * a.mass u.G u.H X Y

theorem Admissible.read_state (h : Admissible u z) (a : Traces.State) (t : Zone) (j : ℕ)
    (s : Sample) :
    u.book.part (State.tag a) t j s = JointAvg r (fun X Y =>
      u.densityOf a t X Y * (chosen u t ((State.tag a).choose X Y)^j * s.expr u (State.tag a) X Y)) := by
  simp only [h.read_part,state_tag,tag_select,Setup.densityOf,mul_assoc]

#print axioms read_bin
#print axioms Admissible.remainder
#print axioms Admissible.read_part
#print axioms Admissible.read_state
end Erdos1020.Slice.Traces.Moments
