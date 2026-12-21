import Erdos1020General.TraceModel

/-! Charge failure of a singleton to the exterior mass, even after
conditioning on the omission of a particular exterior point. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r s : ℕ} {M T : Row n} {G : Family n} {H f : Row n → ℝ} {i : Fin n}

def single (s : ℕ) (M : Row n) (f : Row n → ℝ) :=
  block s 1 M (fun X => 1-f X)

theorem Frame.singletons (p : Frame m r M T) (o : OnLine (m+1) r G H) :
    price (m+1) r*lowerFail (m+1) r*single r M (ind G) T +
      retention m r*lowerFail (m+1) r*single (r-1) M H T ≤ mass m r G H T := by
  have a := p.hm
  have t := p.hr
  have g : 1 ≤ M.card := by rw [p.size]; omega
  have v : 2 ≤ m+1 := by omega
  have b : 2 ≤ r := by omega
  have l := singleton_cost (ind_range G) g (by omega : 1 ≤ r) T
  have u := singleton_cost o.range g (by omega : 1 ≤ r-1) T
  rw [p.singles.1] at l
  rw [p.singles.2] at u
  have z : deficit (m+1) r T.card M G H T = mass m r G H T := by
    rw [deficit,p.balance o,mul_div_cancel_left₀ _ (low_pos v b).ne']
  rw [normalized v b] at z
  rw [mul_assoc,← z]
  exact add_le_add (mul_le_mul_of_nonneg_left l (price_pos v b).le) u

theorem single_omit (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (hi : i ∈ T)
    (hs : 2 ≤ s) (M : Row n) :
    (1-((s-1:ℕ):ℝ)/T.card)*single s M f (T.erase i) ≤ single s M f T := by
  unfold single block
  rw [← avg_mul_left]
  refine avg_mono fun J _ => ?_
  dsimp only
  rw [condition hi (by omega : 1 ≤ s-1) (fun Y => 1-f (J ∪ Y))]
  refine le_add_of_nonneg_left (mul_nonneg (by positivity) ?_)
  exact (avg_range fun Y _ => ⟨sub_nonneg.mpr (h _).2,sub_le_self _ (h _).1⟩).1

theorem Frame.omission (p : Frame m r M T) :
    (1+xParam m)*(1-((r-1:ℕ):ℝ)/T.card) = 1 ∧
    (1+xParam m)*retention m r*(1-((r-1-1:ℕ):ℝ)/T.card) = 1 := by
  have h := p.hm
  have t := p.hr
  have mp : 0 < (m:ℝ) := by positivity
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [xParam,retention,p.pop,Nat.cast_mul,Nat.cast_add,
    Nat.cast_sub (show 1 ≤ r-1 by omega),Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  constructor <;> field_simp <;> ring

theorem Frame.omit_price (p : Frame m r M T) (o : OnLine (m+1) r G H) (hi : i ∈ T) :
    price (m+1) r*lowerFail (m+1) r*single r M (ind G) (T.erase i) +
      lowerFail (m+1) r*single (r-1) M H (T.erase i) ≤ (1+xParam m)*mass m r G H T := by
  have hm := p.hm
  have hr := p.hr
  have a := single_omit (ind_range G) hi (by omega : 2 ≤ r) M
  have b := single_omit o.range hi (by omega : 2 ≤ r-1) M
  have x := x_pos (by omega : 2 ≤ m)
  have z := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have c := price_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have u : 0 ≤ retention m r := by unfold retention; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.singletons o) (by positivity))
  rw [mul_add]
  apply add_le_add
  · have l := mul_le_mul_of_nonneg_left a
      (show 0 ≤ (1+xParam m)*(price (m+1) r*lowerFail (m+1) r) by positivity)
    linarith only [l,congrArg (· * (price (m+1) r*lowerFail (m+1) r*single r M (ind G)
      (T.erase i))) p.omission.1]
  have l := mul_le_mul_of_nonneg_left b
    (show 0 ≤ (1+xParam m)*(retention m r*lowerFail (m+1) r) by positivity)
  linarith only [l,congrArg (· * (lowerFail (m+1) r*single (r-1) M H (T.erase i))) p.omission.2]

#print axioms Frame.singletons
#print axioms Frame.omit_price
end Erdos1020.Slice.Traces
