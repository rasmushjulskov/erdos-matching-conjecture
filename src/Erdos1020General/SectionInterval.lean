import Erdos1020General.SectionTransfer
import Erdos1020General.PencilStrip

/-! A reciprocal rank interval, with zero as a sentinel for no upper bound. -/

namespace Erdos1020.Slice.Ordered.Sections

open Traces.Pencil.Calc

open Parameters
variable {k r i j : ℕ}

def Within (i j r : ℕ) : Prop := i ≤ r ∧ (j = 0 ∨ r ≤ j)
def Covers (k i j : ℕ) : Prop :=
  ∀ r, 3 ≤ r → Within i j r → Finish ((k+1)*r-1) k r

def around (l u : Ball) : Ball :=
  ((u.add l).div (Ball.one 2)).add (((u.sub l).div (Ball.one 2)).mul Ball.span)

def ranks (i j : ℕ) :=
  around (if j = 0 then Ball.one 0 else reci j) (reci i)

def intervalCheck (k i j : ℕ) (h : Hint) :=
  passes Ball.pos (Traces.Pencil.Calc.vertical k (ranks i j)) h

theorem interpolate {l x y : ℝ} (a : l ≤ x) (b : x ≤ y) :
    ∃ t, |t| ≤ 1 ∧ x = (y+l)/2+(y-l)/2*t := by
  rcases (a.trans b).eq_or_lt with h | h
  · exact ⟨0,by norm_num,by linarith⟩
  have p := sub_pos.mpr h
  refine ⟨(2*x-y-l)/(y-l),?_,?_⟩
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ p]; linarith
    · rw [div_le_iff₀ p]; linarith
  · field_simp
    ring

theorem around_fits {p q : Ball} {l x y : ℝ} (a : l ≤ x) (b : x ≤ y)
    (lo : p.Fits l) (hi : q.Fits y) : (around p q).Fits x := by
  obtain ⟨t,c,h⟩ := interpolate a b
  rw [h]
  have two : (Ball.one 2).Fits 2 := by simpa using Ball.one_fits 2
  exact ((hi.add lo).divide two (fun _ => rfl)).add
    (((hi.sub lo).divide two (fun _ => rfl)).mul (Ball.span_fits c))

theorem ranks_fits (hr : 3 ≤ r) (hi : 1 ≤ i) (w : Within i j r) :
    (ranks i j).Fits (reciprocal r) := by
  have b : reciprocal r ≤ reciprocal i :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < i)) (by exact_mod_cast w.1)
  unfold ranks
  split_ifs with h
  · exact around_fits (rec_pos (by omega : 1 ≤ r)).le b
      (by simpa using Ball.one_fits 0) (Ball.closed.toSound.reci i)
  have a : reciprocal j ≤ reciprocal r :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < r))
      (by exact_mod_cast (w.2.resolve_left h))
  exact around_fits a b (Ball.closed.toSound.reci j) (Ball.closed.toSound.reci i)

theorem covered {h : Hint} (hk : 2 ≤ k) (hi : 1 ≤ i) (ok : intervalCheck k i j h = true) :
    Covers k i j := by
  intro r hr w
  apply finite_test (v := @Hint.read ℝ reals h) hk hr rfl
  rw [← lineY_eq hk hr]
  exact passes_ok Ball.closed.toSound (fun _ _ h t => h.strict t)
    (Ball.closed.toSound.vertical (ranks_fits hr hi w) k) ok

theorem Covers.join {m : ℕ} (a : Covers k i m) (b : Covers k (m+1) j) :
    Covers k i j := by
  intro r hr h
  rcases le_or_gt r m with p | p
  · exact a r hr ⟨h.1,Or.inr p⟩
  · exact b r hr ⟨p,h.2⟩

#print axioms interpolate
#print axioms around_fits
#print axioms ranks_fits
#print axioms covered
#print axioms Covers.join
end Erdos1020.Slice.Ordered.Sections
