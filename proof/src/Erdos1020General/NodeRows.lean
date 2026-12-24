import Erdos1020General.NodeTable

/-! Soundness of one row of the rounded table. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

namespace Table

/-! The list bounds the function from the given index on. -/
def Dom (f : ℕ → ℝ) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, x::xs => f i ≤ (x:ℝ)/Q ∧ Dom f (i+1) xs

theorem Dom.sum {f : ℕ → ℝ} : ∀ {i l}, Dom f i l →
    ∑ k ∈ range l.length, f (i+k) ≤ (l.sum:ℝ)/Q
  | _, [], _ => by simp
  | i, x::xs, h => by
    have t := h.2.sum
    rw [List.length_cons,sum_range_succ',List.sum_cons,Nat.cast_add,add_div,add_zero,add_comm]
    refine add_le_add h.1 (le_trans (le_of_eq ?_) t)
    exact sum_congr rfl fun k _ => by rw [show i+(k+1) = i+1+k by omega]

theorem scan_length (I R : ℕ → ℕ) : ∀ (l : List ℕ) (i v : ℕ), (scan I R i v l).length = l.length
  | [], _, _ => rfl
  | x::xs, i, v => by simp [scan,scan_length I R xs]

theorem row_length (I R : ℕ → ℕ) (l : List ℕ) : (row I R l).length = l.length := by
  cases l with
  | nil => rfl
  | cons x xs => simp [row,scan_length]

theorem chain_length (R : ℕ → ℕ) : ∀ k i v, (chain R k i v).length = k
  | 0, _, _ => rfl
  | k+1, i, v => by simp [chain,chain_length R k]

theorem unit_length (n : ℕ) : (unit n).length = n := by cases n <;> simp [unit]

/-! Multiplication by an upper bound on a factor, with the result rounded up. -/
theorem step_up {f g : ℝ} {x a : ℕ} (h : f ≤ (x:ℝ)/Q) (k : g ≤ (a:ℝ)/Q) (g0 : 0 ≤ g) :
    f*g ≤ (up (x*a) Q:ℝ)/Q := by
  have q := Qr
  have t : f*g ≤ (x:ℝ)/Q*((a:ℝ)/Q) := mul_le_mul h k g0 (by positivity)
  have u := div_le_div_of_nonneg_right (up_ok (a := x*a) Q_pos) q.le
  apply t.trans (le_trans (le_of_eq _) u)
  rw [Nat.cast_mul]
  field_simp

section
variable {f h g r : ℕ → ℝ} {I R : ℕ → ℕ}

theorem scan_ok (inv : ∀ i, g i ≤ (I i:ℝ)/Q) (rat : ∀ i, r i ≤ (R i:ℝ)/Q)
    (g0 : ∀ i, 0 ≤ g i) (r0 : ∀ i, 0 ≤ r i)
    (e : ∀ i, h (i+1) = f (i+1)*g (i+1)+h i*r i) :
    ∀ (l : List ℕ) (i v : ℕ), Dom f (i+1) l → h i ≤ (v:ℝ)/Q → Dom h (i+1) (scan I R i v l)
  | [], _, _, _, _ => trivial
  | x::xs, i, v, a, b => by
    have w : h (i+1) ≤ ((up (x*I (i+1)) Q+up (v*R i) Q:ℕ):ℝ)/Q := by
      rw [e,Nat.cast_add,add_div]
      exact add_le_add (step_up a.1 (inv _) (g0 _)) (step_up b (rat _) (r0 _))
    exact ⟨w,scan_ok inv rat g0 r0 e xs _ _ a.2 w⟩

theorem row_ok (inv : ∀ i, g i ≤ (I i:ℝ)/Q) (rat : ∀ i, r i ≤ (R i:ℝ)/Q)
    (g0 : ∀ i, 0 ≤ g i) (r0 : ∀ i, 0 ≤ r i) (z : h 0 = f 0*g 0)
    (e : ∀ i, h (i+1) = f (i+1)*g (i+1)+h i*r i) {l : List ℕ} (d : Dom f 0 l) :
    Dom h 0 (row I R l) := by
  cases l with
  | nil => trivial
  | cons x xs =>
    have w : h 0 ≤ (up (x*I 0) Q:ℝ)/Q := by rw [z]; exact step_up d.1 (inv 0) (g0 0)
    exact ⟨w,scan_ok inv rat g0 r0 e xs 0 _ d.2 w⟩

theorem chain_ok (rat : ∀ i, r i ≤ (R i:ℝ)/Q) (r0 : ∀ i, 0 ≤ r i)
    (e : ∀ i, h (i+1) = h i*r i) :
    ∀ (k i v : ℕ), h i ≤ (v:ℝ)/Q → Dom h i (chain R k i v)
  | 0, _, _, _ => trivial
  | k+1, i, v, b => ⟨b,chain_ok rat r0 e k _ _ (by rw [e]; exact step_up b (rat _) (r0 _))⟩

theorem power_ok (rat : ∀ i, r i ≤ (R i:ℝ)/Q) (r0 : ∀ i, 0 ≤ r i)
    (e : ∀ i, h (i+1) = h i*r i) (k i v : ℕ) (b : h i ≤ (v:ℝ)/Q) :
    h (i+k) ≤ (power Q R k i v:ℝ)/Q := by
  induction k generalizing i v with
  | zero => exact b
  | succ k ih =>
    have w : h (i+1) ≤ (up (v*R i) Q:ℝ)/Q := by rw [e]; exact step_up b (rat _) (r0 _)
    have t := ih (i+1) _ w
    rw [Nat.add_right_comm] at t
    rw [power,← Nat.add_assoc]
    exact t
end

theorem unit_ok (p : Data) : ∀ n, Dom (fun i => p.term i []) 0 (unit n)
  | 0 => trivial
  | n+1 => by
    refine ⟨?_,?_⟩
    · dsimp only
      rw [Data.term,div_self Qr.ne']
    have z : ∀ (k i : ℕ), Dom (fun i => p.term i []) (i+1) (List.replicate k 0) := by
      intro k
      induction k with
      | zero => exact fun _ => trivial
      | succ k ih =>
        intro i
        refine ⟨?_,ih _⟩
        dsimp only
        rw [Data.term,Nat.cast_zero,zero_div]
    exact z n 0

end Table

#print axioms Table.Dom.sum
#print axioms Table.row_ok
#print axioms Table.power_ok
#print axioms Table.unit_ok
end Erdos1020.Slice.Traces.Peak.Nodes
