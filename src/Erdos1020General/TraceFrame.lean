import Erdos1020General.TraceLoss

/-! The first m marks and the (m+1)(r-1) remaining ordinary labels. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n}

structure Frame (m r : ℕ) (M T : Row n) : Prop where
  hm : 2 ≤ m
  hr : 3 ≤ r
  order : Earlier M T
  all : M ∪ T = univ
  size : M.card = m
  pop : T.card = (m+1)*(r-1)

theorem Frame.total (p : Frame m r M T) : M.card+T.card = (m+1)*r-1 := by
  have a := p.hr
  rw [p.size,p.pop,Nat.mul_sub,Nat.mul_one]
  have z := Nat.mul_le_mul_left (m+1) (show 1 ≤ r by omega)
  rw [Nat.mul_one] at z
  omega

theorem Frame.ground (p : Frame m r M T) : n = (m+1)*r-1 := by
  rw [← p.total,← card_union_of_disjoint p.order.disjoint,p.all,card_univ,Fintype.card_fin]

theorem Frame.room (p : Frame m r M T) : 2*r ≤ T.card := by
  have a := p.hr
  have h := p.hm
  rw [p.pop]
  exact (show 2*r ≤ 3*(r-1) by omega).trans
    (Nat.mul_le_mul_right _ (show 3 ≤ m+1 by omega))

theorem Frame.after (p : Frame m r M T) :
    T.card-r+1 = m*(r-1) ∧ M.card+(T.card-r) = m*r-1 := by
  have a := p.hr
  have t := p.total
  rw [Nat.succ_mul] at t
  have v := p.pop
  rw [Nat.succ_mul] at v
  have u := p.room
  omega

def marks (n m : ℕ) := (ext n (m+1))ᶜ

theorem initial (hm : 2 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1) :
    Frame m r (marks n m) (ext n (m+1)) := by
  have h := Nat.mul_le_mul_left (m+1) hr
  have room : m < n := by omega
  have e : marks n m = Iio (⟨m,room⟩ : Fin n) := by
    ext i
    simp [marks,ext,Fin.lt_def]
  have a : (marks n m).card = m := by rw [e,Fin.card_Iio]
  have u : marks n m ∪ ext n (m+1) = univ := by
    ext i
    simp only [marks,mem_union,mem_compl,mem_univ]
    tauto
  have ord : Earlier (marks n m) (ext n (m+1)) := by
    rw [e]
    intro i hi j hj
    exact (mem_Iio.mp hi).trans_le (show (⟨m,room⟩ : Fin n) ≤ j by
      simpa [ext,Fin.le_def] using (mem_filter.mp hj).2)
  refine ⟨hm,hr,ord,u,a,?_⟩
  have v := congrArg Finset.card u
  rw [card_union_of_disjoint ord.disjoint,a,card_univ,Fintype.card_fin] at v
  rw [Nat.mul_sub,Nat.mul_one]
  omega

def lowerFail (k r : ℕ) := 1-target k r

theorem lower_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    lowerFail m r = (((m*r-1)-(m-1)).choose (r-1):ℝ)/(m*r-1).choose (r-1) := by
  rw [lowerFail,target_eq hm hr rfl,sub_sub_cancel,ChordCut.avoidance]
  push_cast
  rfl

theorem fail_eq (hm : 2 ≤ m) (hr : 2 ≤ r) :
    failure m r = (1-1/(r:ℝ))*lowerFail m r := by
  unfold lowerFail
  have a := failure_ratio hm hr
  unfold eMin at a
  linarith only [a]

theorem Frame.old (p : Frame m r M T) :
    avoid r M.card T.card = failure (m+1) r ∧
    avoid (r-1) M.card T.card = lowerFail (m+1) r := by
  have h := p.hm
  have t := p.hr
  rw [lower_eq (by omega) (by omega),failure,← p.total,Nat.add_sub_cancel,
    ← p.size,Nat.add_sub_cancel_left]
  exact ⟨rfl,rfl⟩

#print axioms initial
#print axioms Frame.old
end Erdos1020.Slice.Traces
