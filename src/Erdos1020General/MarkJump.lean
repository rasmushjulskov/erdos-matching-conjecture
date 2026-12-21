import Erdos1020General.MarkSecant

/-! The exact first increments in the two secants after the removal
of one extra label. Parameter t is the new row size. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {q k j m a t : ℕ}

theorem endpoint_add (hm : 1 ≤ m) (room : m+j ≤ q) :
    (endpoint q j (m-1)-endpoint q j m)*((q:ℝ)-m+1-j) = endpoint q j m*j := by
  have b : q-(m-1) = q-m+1 := by omega
  have u := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq (q-m) j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : j ≤ q-m+1),
    Nat.cast_add,Nat.cast_sub (by omega : m ≤ q),Nat.cast_one] at u
  have v : (0:ℝ) < q.choose j := by exact_mod_cast Nat.choose_pos (show j ≤ q by omega)
  rw [endpoint,endpoint,b]
  field_simp
  linarith only [u]

def newUpper (m t : ℕ) := endpoint ((m+1)*t-1) t (m-1)
def newLower (m t : ℕ) := endpoint ((m+1)*t-1) (t-1) (m-1)

theorem step_room (hm : 2 ≤ m) (ht : 2 ≤ t) : m+t ≤ (m+1)*t-1 := by
  have := Nat.mul_le_mul_left m ht
  rw [Nat.succ_mul]
  omega

theorem upper_price_jump (hm : 2 ≤ m) (ht : 2 ≤ t) :
    m*(newUpper m t-failure (m+1) t) = failure (m+1) t/(1-1/(t:ℝ)) := by
  have r := step_room hm ht
  have e : endpoint ((m+1)*t-1) t m = failure (m+1) t := by
    rw [failure,endpoint,Nat.add_sub_cancel]
  have v := endpoint_add (by omega : 1 ≤ m) r
  rw [Nat.cast_sub (by omega : 1 ≤ (m+1)*t),Nat.cast_mul,Nat.cast_add,Nat.cast_one,e,← newUpper] at v
  have a : 0 < 1-1/(t:ℝ) := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr
    (by simpa using (show (1:ℝ) < t by exact_mod_cast (show 1 < t by omega))))
  rw [eq_div_iff a.ne']
  field_simp
  linarith only [v]

theorem lower_price_jump (hm : 2 ≤ m) (ht : 2 ≤ t) :
    m*(newLower m t-lowerFail (m+1) t) =
      lowerFail (m+1) t*(1-1/(t:ℝ))/(1-1/(t:ℝ)+xParam m*(1/t)) := by
  have r := step_room hm ht
  have e : endpoint ((m+1)*t-1) (t-1) m = lowerFail (m+1) t := endpoint_lower (by omega) ht
  have v := endpoint_add (by omega : 1 ≤ m) (by omega : m+(t-1) ≤ (m+1)*t-1)
  rw [Nat.cast_sub (by omega : 1 ≤ (m+1)*t),Nat.cast_mul,Nat.cast_add,Nat.cast_one,e,
    Nat.cast_sub (by omega : 1 ≤ t),Nat.cast_one,← newLower] at v
  have a : 0 < 1-1/(t:ℝ) := sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr
    (by simpa using (show (1:ℝ) < t by exact_mod_cast (show 1 < t by omega))))
  have g : 0 < 1-1/(t:ℝ)+xParam m*(1/t) :=
    add_pos a (mul_pos (x_pos hm) (by positivity))
  rw [eq_div_iff g.ne',xParam]
  field_simp
  linarith only [v]

theorem new_steps (hm : 2 ≤ m) (ht : 2 ≤ t) :
    0 ≤ 1-failure (m+1) t-m*(newUpper m t-failure (m+1) t) ∧
    0 ≤ 1-lowerFail (m+1) t-m*(newLower m t-lowerFail (m+1) t) := by
  have r := step_room hm ht
  have k : 2 ≤ m+1 := by omega
  have e : endpoint ((m+1)*t-1) (t-1) m = lowerFail (m+1) t := endpoint_lower k ht
  rw [← e]
  exact ⟨endpoint_jump hm r,endpoint_jump hm (by omega : m+(t-1) ≤ (m+1)*t-1)⟩

#print axioms upper_price_jump
#print axioms lower_price_jump
#print axioms new_steps
end Erdos1020.Slice.Traces
