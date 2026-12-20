import Erdos1020General.GraphRigidity

/-! At equality, the degree-zero portion of the three-row certificate
leaves four possible sorted scores. No kernel classification in the
positive degrees will be needed. -/

namespace Erdos1020.ThreePatterns
open Finset Twin
variable {n d : ℕ} {G H : Family n} {u v : Fin n} {A B C X : Finset (Fin n)}

def score (G H : Family n) (u v : Fin n) (A : Finset (Fin n)) : ℕ :=
  if A ∈ H then 3 else (if insert u A ∈ G then 1 else 0) + if insert v A ∈ G then 1 else 0

def allowed (a b c : ℕ) : Prop :=
  (a = 3 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 3 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 3) ∨
  (a = 3 ∧ b = 3 ∧ c = 0) ∨ (a = 3 ∧ b = 0 ∧ c = 3) ∨ (a = 0 ∧ b = 3 ∧ c = 3) ∨
  (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 3 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 3) ∨
  (a = 2 ∧ b = 2 ∧ c = 2)

def Patterns (d : ℕ) (G H : Family n) : Prop :=
  ∀ (u v : Fin n) (A B C : Finset (Fin n)), u ≠ v →
    A.card = d → B.card = d → C.card = d →
    u ∉ A → u ∉ B → u ∉ C → v ∉ A → v ∉ B → v ∉ C →
    Disjoint A B → Disjoint A C → Disjoint B C →
    allowed (score G H u v A) (score G H u v B) (score G H u v C)

def SingleExchange (d : ℕ) (G : Family n) : Prop :=
  ∀ X : Finset (Fin n), X.card = d+1 → X ∉ G → ∀ v, v ∉ X →
    ∀ i ∈ X, ∀ j ∈ X, insert v (X.erase i) ∈ G ↔ insert v (X.erase j) ∈ G

def AtThree : Prop :=
  ∀ n d : ℕ, n = 3*(d+1)-1 → 2 ≤ d →
   ∀ G H : Family n, IsLeftShifted G → (∀ X ∈ G, X.card = d+1) →
    IsLeftShifted H → H ⊆ eligible 3 (d+1) G →
    G.card * star n 2 d + H.card * (n-2).choose (d+1) =
      n.choose (d+1) * star n 2 d → Patterns d G H

lemma prefer (sh : IsLeftShifted G) (lt : u < v) (off : u ∉ A) (out : v ∉ A)
    (m : insert v A ∈ G) : insert u A ∈ G := by
  have t := sh u v lt _ m (mem_insert_self _ _) (by simp [off,lt.ne])
  rwa [erase_insert out] at t

/-- If the first row rejects one spare, every other row outside the
lower family must reject that same spare. In a split score the smaller
spare is the one accepted, by shifting. -/
lemma rejects (sh : IsLeftShifted G) (ins : Completes G H)
    (pat : allowed (score G H u v A) (score G H u v B) (score G H u v C))
    (ne : u ≠ v) (ua : u ∉ A) (va : v ∉ A) (ub : u ∉ B) (vb : v ∉ B)
    (out : insert u A ∉ G) (no : B ∉ H) : insert u B ∉ G := by
  intro m
  have na : A ∉ H := fun h => out (ins A h u ua)
  have cond : score G H u v A ≤ 1 := by
    simp [score,out,na]
    split <;> omega
  have lo : 1 ≤ score G H u v B ∧ score G H u v B ≤ 2 := by
    simp only [score,ite_eq_right no,ite_eq_left m]
    split <;> omega
  unfold allowed at pat
  obtain ⟨hit,fail⟩ : score G H u v A = 1 ∧ score G H u v B = 1 := by omega
  rcases ne.lt_or_gt with uv | vu
  · have yes : insert v A ∈ G := by simpa [score,na,out] using hit
    exact out (prefer sh uv ua va yes)
  have yes := prefer sh vu vb ub m
  simp [score,no,m,yes] at fail

lemma third (pop : n = 3*(d+1)-1) (sz : X.card = d+1) (vX : v ∉ X)
    (cb : B.card = d) (vb : v ∉ B) (xb : Disjoint X B) :
    ∃ C : Finset (Fin n), C.card = d ∧ Disjoint X C ∧ v ∉ C ∧ Disjoint B C := by
  let C := (insert v (X ∪ B))ᶜ
  have cc : C.card = d := by
    unfold C
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem (by simp [vX,vb]),
      card_union_of_disjoint xb,sz,cb]
    omega
  have split : Disjoint (insert v (X ∪ B)) C :=
    subset_compl_iff_disjoint_left.mp (Subset.rfl : C ⊆ (insert v (X ∪ B))ᶜ)
  obtain ⟨no,ds⟩ := disjoint_insert_left.mp split
  exact ⟨C,cc,(disjoint_union_left.mp ds).1,no,(disjoint_union_left.mp ds).2⟩

lemma on_missing (pat : Patterns d G H) (sz : X.card = d+1) (vX : v ∉ X)
    (cb : B.card = d) (vb : v ∉ B) (xb : Disjoint X B)
    (cc : C.card = d) (xc : Disjoint X C) (vc : v ∉ C) (bc : Disjoint B C) (hu : u ∈ X) :
    allowed (score G H u v (X.erase u)) (score G H u v B) (score G H u v C) := by
  apply pat u v _ _ _ (fun h => vX (h ▸ hu)) (by rw [card_erase_of_mem hu,sz]; omega) cb cc
    (notMem_erase _ _) (disjoint_left.mp xb hu) (disjoint_left.mp xc hu)
    (fun h => vX (mem_of_mem_erase h)) vb vc
    (xb.mono_left (erase_subset _ _)) (xc.mono_left (erase_subset _ _)) bc

theorem absent_tail (pop : n = 3*(d+1)-1) (sh : IsLeftShifted G) (ins : Completes G H)
    (pat : Patterns d G H) (sz : X.card = d+1) (miss : X ∉ G) (hu : u ∈ X)
    (cb : B.card = d) (xb : Disjoint X B) (no : B ∉ H) : insert u B ∉ G := by
  have lt : (X ∪ B).card < (univ : Finset (Fin n)).card := by
    rw [card_union_of_disjoint xb,sz,cb,card_univ,Fintype.card_fin]
    omega
  obtain ⟨v,_,voff⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨vx,vb⟩ := not_or.mp (mt mem_union.mpr voff)
  obtain ⟨C,cc,xc,vc,bc⟩ := third pop sz vx cb vb xb
  exact rejects sh ins (on_missing pat sz vx cb vb xb cc xc vc bc hu)
    (fun h => vx (h ▸ hu)) (notMem_erase _ _) (fun h => vx (mem_of_mem_erase h))
    (disjoint_left.mp xb hu) vb (by rwa [insert_erase hu]) no

/-- With one spare known to fail on A, the other spare succeeds
there exactly when the scores of the other rows sum to four. -/
lemma detects (pat : allowed (score G H u v A) (score G H u v B) (score G H u v C))
    (ins : Completes G H) (off : u ∉ A) (out : insert u A ∉ G) :
    insert v A ∈ G ↔ score G H u v B + score G H u v C = 4 := by
  have na : A ∉ H := fun h => out (ins A h u off)
  have cond : insert v A ∈ G ↔ score G H u v A = 1 := by simp [score,out,na]
  have low : score G H u v A ≤ 1 := by simp [score,out,na]; split <;> omega
  rw [cond]
  unfold allowed at pat
  omega

theorem single (pop : n = 3*(d+1)-1) (sh : IsLeftShifted G) (ins : Completes G H)
    (pat : Patterns d G H) : SingleExchange d G := by
  intro X sz miss v vx i hi j hj
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq
    (show d ≤ (insert v X)ᶜ.card by
      rw [card_compl,Fintype.card_fin,card_insert_of_notMem vx,sz]; omega)
  obtain ⟨vb,xb⟩ := disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp hb)
  obtain ⟨C,cc,xc,vc,bc⟩ := third pop sz vx cb vb xb
  have test (u) (hu : u ∈ X) := detects (on_missing pat sz vx cb vb xb cc xc vc bc hu)
    ins (notMem_erase _ _) (by rwa [insert_erase hu])
  have same (Y : Finset (Fin n)) (cy : Y.card = d) (xy : Disjoint X Y) :
      score G H i v Y = score G H j v Y := by
    by_cases h : Y ∈ H
    · simp [score,h]
    simp [score,h,absent_tail pop sh ins pat sz miss hi cy xy h,
      absent_tail pop sh ins pat sz miss hj cy xy h]
  rw [test i hi,test j hj,same B cb xb,same C cc xc]

#print axioms single
#print axioms rejects
#print axioms absent_tail
end Erdos1020.ThreePatterns
