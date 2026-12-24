import Erdos1020General.RankThreeScore

/-! Combine separately checked groups of columns. One last identity shows
that the constant column outweighs all other charges. -/

open Finset
namespace Erdos1020.RankThree
open Symbolic

/-- Test a consecutive range of indices. -/
def every (f : ℕ → Bool) (i n : ℕ) : Bool := (List.range' i n).all f

theorem every_join {f : ℕ → Bool} {i j n k : ℕ} (a : every f i n = true) (b : every f j k = true)
    (e : i+n = j) : every f i (n+k) = true := by
  subst j
  rw [every,← List.range'_append_1,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem every_at {f : ℕ → Bool} {i n : ℕ} (a : every f 0 n = true) (h : i < n) : f i = true := by
  rw [every,List.all_eq_true] at a
  exact a i (by simp [List.mem_range'_1,h])

variable {s : ℝ} {i j n k t u N H : ℕ} (w A : ℕ → ℕ) (cols : ℕ → List Bunch) (cap : ℕ → ℕ)

def allOk (N H i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => colOk w A cols N H i && allOk N H (i+1) n

/-- Columns `i` to `i+n-1` are well formed and their charges sum to `t`. -/
def spanOk (N H i n t : ℕ) : Bool :=
  allOk w A cols N H i n && Nat.beq (stack w A cols cap i n base) t

variable {w A cols cap}

theorem allOk_at : ∀ {n i : ℕ}, allOk w A cols N H i n = true → ∀ j < n,
    colOk w A cols N H (i+j) = true
  | n+1,i,h,j,hj => by
    simp only [allOk,Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [show i+(j+1) = i+1+j by omega]
      exact allOk_at h.2 j (by omega)

theorem allOk_append : ∀ {n i : ℕ}, allOk w A cols N H i n = true →
    allOk w A cols N H (i+n) k = true → allOk w A cols N H i (n+k) = true
  | 0,i,_,h => by simpa using h
  | n+1,i,a,b => by
    rw [show n+1+k = (n+k)+1 by omega]
    simp only [allOk,Bool.and_eq_true] at a ⊢
    exact ⟨a.1,allOk_append a.2 (by rwa [show i+1+n = i+(n+1) by omega])⟩

theorem stack_append (m : ℕ) : ∀ (n i : ℕ),
    stack w A cols cap i (n+k) m = stack w A cols cap i n m + stack w A cols cap (i+n) k m
  | 0,i => by simp [stack]
  | n+1,i => by
    rw [show n+1+k = (n+k)+1 by omega,stack,stack,stack_append m n (i+1),
      show i+1+n = i+(n+1) by omega,Nat.add_assoc]

theorem join (a : spanOk w A cols cap N H i n t = true) (b : spanOk w A cols cap N H j k u = true)
    (e : i+n = j) : spanOk w A cols cap N H i (n+k) (t+u) = true := by
  subst j
  simp only [spanOk,Bool.and_eq_true] at a b ⊢
  refine ⟨allOk_append a.1 b.1,?_⟩
  rw [stack_append,Nat.eq_of_beq_eq_true a.2,Nat.eq_of_beq_eq_true b.2]
  exact Nat.beq_refl _

variable (w A cols) in
/-- The constant column cancels all charges and leaves a polynomial with positive constant term. -/
def lastOk (N H t r : ℕ) : Bool :=
  colOk w A cols N H 0 && (Nat.blt 0 (spread 200 32 r 0) &&
    Nat.beq (plusCol w A base (cols 0) + t + spread 200 32 r base) (minusCol w A base (cols 0)))

theorem verdict {n : ℕ} {p y : ℕ → ℝ} {q : ℝ} (hs : 0 ≤ s) (hq : 0 < q)
    (hp : ∀ i < N, A i ≠ 0 → p i * q = signed s 128 (2^127) 28 (A i))
    (a : spanOk w A cols cap N H 1 n t = true) (b : lastOk w A cols N H t u = true)
    (hn : n ≤ 4096) (hc : ∀ j < n+1, cap j ≤ 4096) (y0 : y 0 = 1)
    (hy : ∀ j < n+1, |y j| ≤ cap j) :
    ∑ j ∈ range (n+1), y j * column w s p (cols j) < 0 := by
  simp only [spanOk,Bool.and_eq_true] at a
  simp only [lastOk,Bool.and_eq_true] at b
  obtain ⟨V,lV,oV,bV⟩ := stacked (cap := cap) (y := y) hs hp n 1 (allOk_at a.1)
    (fun j hj => hy _ (by omega)) (fun j hj => hc _ (by omega))
  have b1 := b.1
  simp only [colOk,Bool.and_eq_true] at b1
  have small : cells (cols 0)*(sizeW*sizeA) ≤ 1024*(sizeW*sizeA) :=
    Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true b1.2.1)
  obtain ⟨P,M,lP,lM,e,o⟩ := ((column_duo hp _ b1.1).weaken small).laws
  have lR := real_law s 200 32 u
  have R0 := lR.pos hs (by simpa [Nat.blt_eq] using b.2.1)
  have oR : spread 200 32 u 1 ≤ 32*2^200 := by
    obtain ⟨F,h,-,h'⟩ := spread_poly 200 32 u
    rw [h]; exact h'
  have oV := oV.trans (Nat.mul_le_mul_right _ hn)
  have room : 1024*(sizeW*sizeA) + 4096*(4096*(1024*(sizeW*sizeA))) + 32*2^200 < base := by
    decide +kernel
  have eq := ((lP.add lV).add lR).eq lM base (by omega) (by omega)
    (by rw [Nat.eq_of_beq_eq_true a.2]; exact Nat.eq_of_beq_eq_true b.2.2)
  have tot : (∑ j ∈ range (n+1), y j * column w s p (cols j)) * q ≤ (P - M) + V := by
    rw [sum_range_succ',add_mul,sum_mul,y0,one_mul,e,add_comm]
    refine add_le_add le_rfl (le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) bV)
    rw [add_comm j 1]; ring
  by_contra h
  have := mul_nonneg (not_lt.mp h) hq.le
  linarith

#print axioms join
#print axioms verdict
end Erdos1020.RankThree
