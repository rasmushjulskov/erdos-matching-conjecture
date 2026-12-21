import Erdos1020General.TraceLaw

/-! A three-sample proof of the bound on the second covariance.
This pointwise inequality includes ties in either coordinate. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {α : Type*} {S : Finset α} {c g : α → ℝ} {a b d u v w z : ℝ}

def Aligned (S : Finset α) (c g : α → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, (c i ≤ c j ∧ g i ≤ g j) ∨ (c j ≤ c i ∧ g j ≤ g i)

def wedge (z a b d u v : ℝ) := (b-a)*(v-u)*(z+d-a-b)
def cycleCost (z a b d u v w : ℝ) :=
  wedge z a b d u v + wedge z b d a v w + wedge z d a b w u

theorem cycle_turn (z a b d u v w : ℝ) :
    cycleCost z a b d u v w = cycleCost z b d a v w u := by unfold cycleCost; ring

theorem cycle_reverse (z a b d u v w : ℝ) :
    cycleCost z a b d u v w = cycleCost z d b a w v u := by unfold cycleCost wedge; ring

theorem cycle_sorted (ab : a ≤ b) (bd : b ≤ d) (dz : d ≤ z) (uv : u ≤ v) (vw : v ≤ w) :
    0 ≤ cycleCost z a b d u v w := by
  have x := sub_nonneg.mpr ab
  have y := sub_nonneg.mpr bd
  have h := sub_nonneg.mpr (ab.trans bd)
  have f := sub_nonneg.mpr uv
  have g := sub_nonneg.mpr vw
  have t := sub_nonneg.mpr (uv.trans vw)
  have e : cycleCost z a b d u v w =
      (z-d)*((b-a)*(v-u)+(d-b)*(w-v)+(d-a)*(w-u)) +
      (w-u)*(b-a)^2 + (v-u)*(b-a)*(3*(d-b)+(b-a)) := by
    unfold cycleCost wedge
    ring
  rw [e]
  have p := sub_nonneg.mpr dz
  positivity

theorem Aligned.cycle (al : Aligned S c g) (cap : ∀ i ∈ S, c i ≤ z)
    (i : α) (hi : i ∈ S) (j : α) (hj : j ∈ S) (k : α) (hk : k ∈ S) :
    0 ≤ cycleCost z (c i) (c j) (c k) (g i) (g j) (g k) := by
  have x := al i hi j hj
  have y := al j hj k hk
  have t := al k hk i hi
  rcases x with ⟨ij,uv⟩|⟨ji,vu⟩
  · rcases y with ⟨jk,vw⟩|⟨kj,wv⟩
    · exact cycle_sorted ij jk (cap k hk) uv vw
    rcases t with ⟨ki,wu⟩|⟨ik,uw⟩
    · rw [← cycle_turn]
      exact cycle_sorted ki ij (cap j hj) wu uv
    rw [cycle_reverse,← cycle_turn]
    exact cycle_sorted ik kj (cap j hj) uw wv
  rcases t with ⟨ki,wu⟩|⟨ik,uw⟩
  · rcases y with ⟨jk,vw⟩|⟨kj,wv⟩
    · rw [cycle_turn]
      exact cycle_sorted jk ki (cap i hi) vw wu
    rw [cycle_reverse]
    exact cycle_sorted kj ji (cap i hi) wv vu
  rw [cycle_reverse,cycle_turn]
  exact cycle_sorted ji ik (cap k hk) vu uw

def tripleMean (S : Finset α) (f : α → α → α → ℝ) :=
  avg S fun i => avg S fun j => avg S (f i j)

theorem triple_turn (S : Finset α) (f : α → α → α → ℝ) :
    tripleMean S (fun i j k => f j k i) = tripleMean S f := by
  unfold tripleMean
  rw [avg_swap]
  exact avg_congr fun j _ => avg_swap S S (fun i k => f j k i)

theorem triple_pos {f : α → α → α → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, 0 ≤ f i j k+f j k i+f k i j) :
    0 ≤ tripleMean S f := by
  have p : 0 ≤ tripleMean S (fun i j k => f i j k+f j k i+f k i j) :=
    div_nonneg (sum_nonneg fun i hi => div_nonneg (sum_nonneg fun j hj =>
      div_nonneg (sum_nonneg fun k hk => h i hi j hj k hk)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  simp only [tripleMean,avg_add] at p
  have a := triple_turn S f
  have b := triple_turn S (fun i j k => f j k i)
  unfold tripleMean at a b ⊢
  linarith only [a,b,p]

#print axioms cycle_sorted
#print axioms Aligned.cycle
#print axioms triple_pos
end Erdos1020.Slice.Traces
