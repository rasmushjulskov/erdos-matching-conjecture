import Erdos1020General.MidTree
import Erdos1020General.MidGoal

/-! A passed subdivision proves the exterior theorem at every rank in its range. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc
variable {i j n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

def slab (L W s S lo hi : ℕ) : Slab Wire :=
  ⟨rounded L,rounded W,rounded s,rounded S,rounded lo,rounded hi⟩

/-- Some subdivision of the box passes. Subdivisions of its halves combine. -/
def Good (κ : ℕ) (d : Rank ℕ) (b : Slab Wire) : Prop :=
  ∃ t, verify κ (rankMap rounded d) b t = true

variable {κ : ℕ} {d : Rank ℕ} {L W s S lo hi c : ℕ}

theorem Good.mass (a : Good κ d (slab L c s S lo hi)) (b : Good κ d (slab c W s S lo hi)) :
    Good κ d (slab L W s S lo hi) := by
  obtain ⟨x,a⟩ := a
  obtain ⟨y,b⟩ := b
  exact ⟨.mass c x y,by rw [verify,Bool.and_eq_true]; exact ⟨a,b⟩⟩

theorem Good.share (a : Good κ d (slab L W s c lo hi)) (b : Good κ d (slab L W c S lo hi)) :
    Good κ d (slab L W s S lo hi) := by
  obtain ⟨x,a⟩ := a
  obtain ⟨y,b⟩ := b
  exact ⟨.share c x y,by rw [verify,Bool.and_eq_true]; exact ⟨a,b⟩⟩

theorem Good.variance (p : (strict (Arithmetic.number 0) (rounded c)).code = true)
    (a : Good κ d (slab L W s S lo c)) (b : Good κ d (slab L W s S c hi)) :
    Good κ d (slab L W s S lo hi) := by
  obtain ⟨x,a⟩ := a
  obtain ⟨y,b⟩ := b
  exact ⟨.variance c x y,by rw [verify,Bool.and_eq_true,Bool.and_eq_true]; exact ⟨⟨p,a⟩,b⟩⟩

def whole : Slab Wire := slab 4000000 26004000 0 100000000 0 0

theorem rounded_value (a : ℕ) : (rounded a).value = (a:ℝ)/100000000 := by
  change (a:ℝ)/((100000000:ℕ):ℝ) = _
  norm_num

theorem starts {v : Report} {V : ℝ} (h : From48.Budget m r v) (top : v.w ≤ 13002/50000) (s : 0 ≤ V) :
    Fits whole.read v ∧ RangeAt whole.read r v V := by
  constructor
  · change (rounded 4000000).value ≤ _ ∧ _ ≤ (rounded 26004000).value ∧
      (rounded 0).value ≤ _ ∧ _ ≤ (rounded 100000000).value
    simp only [rounded_value]
    norm_num
    exact ⟨h.window.le,by linarith only [top],h.fees.2.2⟩
  · change (rounded 0).value*_ ≤ _ ∧ ((rounded 0).value = 0 ∨ _)
    simp only [rounded_value]
    norm_num
    exact s

theorem reduce (hi : 3 ≤ i) (hk : 48 ≤ κ) (a : (axis κ i j (rankMap rounded d)).code = true)
    (g : Good κ d whole) : Goal κ i j := by
  intro n m r M T G H hm c p o ls lt k l u lo top
  obtain ⟨t,g⟩ := g
  let e := T.orderEmbOfFin rfl
  have im : univ.map e.toEmbedding = T := map_orderEmbOfFin_univ _ _
  have v := From48.report_budget (by omega : 48 ≤ m) p o k l u lo
  have z := span hi hk hm c a
  have pos : 0 < mass m r G H T := lt_trans (by norm_num) lo
  obtain ⟨f0,r0⟩ := starts v top (le_refl 0)
  have q := tree_pos z v f0 r0 g
  have ob := derive p o k ls lt im pos q
  have sh : Sharp m r (report m r M T G H) (observe m r M T G H e.toEmbedding) :=
    get_sharp p o k ls im pos q
  have hr := p.hr
  have room := ob.shape.room
  obtain ⟨f1,r1⟩ := starts v top
    (variance_pos (by omega) (by omega) _ : 0 ≤ (observe m r M T G H e.toEmbedding).V r)
  exact tree_false z v ob sh f1 r1 g

theorem Goal.raise {a b l : ℕ} (hk : κ ≤ l) (x : Goal κ a b) : Goal l a b :=
  fun hm h => x (hk.trans hm) h

/-- Two adjacent rank ranges combine. -/
theorem Goal.join {a b c : ℕ} (x : Goal κ a b) (y : Goal κ (b+1) c) : Goal κ a c := by
  intro n m r M T G H hm h
  rcases le_or_gt r b with k|k
  · exact x hm ⟨h.1,Or.inr k⟩
  · exact y hm ⟨k,h.2⟩

#print axioms starts
#print axioms reduce
#print axioms Goal.raise
#print axioms Goal.join
end Erdos1020.Slice.Traces.Outer.Test.Mid
