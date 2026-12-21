import Erdos1020General.PencilFraction

/-! The point test uses a short integer recurrence for each binomial coefficient. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc

open Parameters

def choose : ℕ → ℕ → ℕ
  | _,0 => 1
  | 0,_+1 => 0
  | n+1,k+1 => (n+1)*choose n k/(k+1)

theorem choose_eq (n k : ℕ) : choose n k = n.choose k := by
  induction k generalizing n with
  | zero => simp [choose]
  | succ k ih =>
    cases n with
    | zero => simp [choose]
    | succ n => rw [choose,ih,Nat.add_one_mul_choose_eq,Nat.mul_div_cancel _ (Nat.succ_pos k)]

namespace Frac

def invNat (n : ℕ) : Frac := ⟨1,0,n⟩
def select (n a b : ℕ) : Frac := ⟨choose (n-max a b) (min a b),0,choose n (min a b)⟩

def row (k r : ℕ) :=
  let d := select (k*r-1) (k-1) r
  let y := invNat r
  d.div ((num 1).sub ((d.mul y).div ((num 1).sub y)))

def grid (m r : ℕ) : Data Frac :=
  let b := row (m+1) r
  let B := row m r
  ⟨invNat m,invNat r,b,B,(B.sub b).mul ((num m).sub (invNat r))⟩

theorem scalar (i j : ℕ) : Exact ⟨i,0,j⟩ ((i:ℝ)/j) := by
  intro u
  change 0 < j at u
  simp only [Nat.cast_zero,sub_zero]
  exact mul_div_cancel₀ _ (by positivity)

theorem reciprocal_exact (n : ℕ) : (invNat n).Exact (reciprocal n) := by
  simpa only [invNat,reciprocal,Nat.cast_one] using scalar 1 n

theorem select_exact (n a b : ℕ) : (select n a b).Exact (smallerChoice n a b) := by
  simp only [select,choose_eq,smallerChoice]
  exact scalar _ _

theorem row_exact (k r : ℕ) : (row k r).Exact (point k r) := by
  have t : (num 1).Exact 1 := by simpa using exact_num 1
  have d := select_exact (k*r-1) (k-1) r
  have h := reciprocal_exact r
  exact d.div (t.sub ((d.mul h).div (t.sub h)))

theorem grid_exact (m r : ℕ) : Related Exact (grid m r) (form (fixed m r)) where
  x := reciprocal_exact _
  y := reciprocal_exact _
  b := row_exact _ _
  B := row_exact _ _
  change := ((row_exact m r).sub (row_exact (m+1) r)).mul ((exact_num m).sub (reciprocal_exact r))

def accepted (m r : ℕ) := check pos (grid m r)

theorem accepted_signs {m r : ℕ} (hm : 2 ≤ m) (hr : 3 ≤ r) (h : accepted m r = true) :
    Signs (exactInputs m r) := by
  rw [← fixed_eq hm hr]
  exact check_sound sound (fun _ _ a => a.positive) (grid_exact m r) h

set_option maxHeartbeats 1500000 in
theorem smallest : Signs (exactInputs 2 3) :=
  accepted_signs (by decide) (by decide) (by decide +kernel)

end Frac

#print axioms choose_eq
#print axioms Frac.grid_exact
#print axioms Frac.accepted_signs
#print axioms Frac.smallest
end Erdos1020.Slice.Traces.Pencil.Calc
