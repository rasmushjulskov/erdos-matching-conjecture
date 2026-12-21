import Erdos1020General.TraceFrame

/-! Exterior and singleton sampling probabilities before and after the
exterior row is removed. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r s q : ℕ} {M T : Row n}

theorem reduce_pop (hs : s ≤ q+1) :
    (q.choose s:ℝ) = (1-(s:ℝ)/((q:ℝ)+1))*(q+1).choose s := by
  have eq : (q.choose s:ℝ)*((q:ℝ)+1) = ((q+1).choose s:ℝ)*((q:ℝ)+1-s) := by
    have a := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq q s)
    simpa [Nat.cast_sub hs] using a
  field_simp
  linarith only [eq]

theorem Frame.before (p : Frame m r M T) :
    ((T.card-r+1).choose r:ℝ)/(m*r-1).choose r = failure m r ∧
    ((T.card-r+1).choose (r-1):ℝ)/(m*r-1).choose (r-1) = lowerFail m r := by
  have h := p.hm
  have t := p.hr
  have u := p.after
  have e : T.card-r+1 = m*r-1-(m-1) := by
    have a := p.size
    omega
  rw [failure,lower_eq (by omega) (by omega),e]
  exact ⟨rfl,rfl⟩

theorem Frame.after_real (p : Frame m r M T) :
    ((T.card-r:ℕ):ℝ)+1 = (m:ℝ)*(r-1) := by
  have h := p.hr
  have t := congrArg (fun z : ℕ => (z:ℝ)) p.after.1
  simpa [Nat.cast_sub (show 1 ≤ r by omega)] using t

theorem Frame.fresh (p : Frame m r M T) :
    avoid r M.card (T.card-r) = (1-1/(r:ℝ)-xParam m)*lowerFail m r ∧
    avoid (r-1) M.card (T.card-r) = (1-xParam m)*lowerFail m r := by
  have h := p.hm
  have t := p.hr
  have room := p.room
  have rp : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have a := p.before.1
  rw [fail_eq (by omega) (by omega)] at a
  unfold avoid xParam
  rw [p.after.2,reduce_pop (show r ≤ T.card-r+1 by omega),
    reduce_pop (show r-1 ≤ T.card-r+1 by omega),p.after_real,mul_div_assoc,mul_div_assoc,
    p.before.2,a,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  constructor <;> field_simp

theorem singleton_ratio (hs : 1 ≤ s) (hq : s ≤ q) (m : ℕ) :
    chance s m q 1 = ((m:ℝ)*s/((q:ℝ)-s+1))*avoid s m q := by
  have t : (q.choose s:ℝ)*s = (q.choose (s-1):ℝ)*((q:ℝ)-s+1) := by
    have e := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq q (s-1))
    rw [Nat.sub_add_cancel hs,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show s-1 ≤ q by omega),
      Nat.cast_sub hs,Nat.cast_one] at e
    rw [sub_sub_eq_add_sub,add_sub_right_comm] at e
    exact e
  have a : 0 < (q:ℝ)-s+1 := by linarith only [show (s:ℝ) ≤ q by exact_mod_cast hq]
  rw [chance,Nat.choose_one_right,avoid,← mul_div_assoc]
  congr 1
  field_simp
  linarith only [congrArg ((m:ℝ) * ·) t]

def retention (m r : ℕ) := (m:ℝ)*(r-1)/((m:ℝ)*(r-1)+1)

theorem Frame.singles (p : Frame m r M T) :
    chance r M.card T.card 1 = lowerFail (m+1) r ∧
    chance (r-1) M.card T.card 1 = retention m r * lowerFail (m+1) r := by
  have h := p.hm
  have t := p.hr
  have a := p.room
  have rp : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have e := p.after_real
  rw [Nat.cast_sub (show r ≤ T.card by omega)] at e
  rw [singleton_ratio (by omega) (by omega),singleton_ratio (by omega) (by omega),
    p.old.1,p.old.2,fail_eq (by omega) (by omega),e,Nat.cast_sub (show 1 ≤ r by omega),
    Nat.cast_one,p.size,retention,show (T.card:ℝ)-(r-1)+1=(m:ℝ)*(r-1)+1 by linarith only [e]]
  refine ⟨?_,rfl⟩
  field_simp

#print axioms Frame.fresh
#print axioms Frame.singles
end Erdos1020.Slice.Traces
