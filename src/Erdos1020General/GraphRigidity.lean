import Erdos1020General.EqualityTransfer

/-! No equality assumption is needed at rank two. The anti-diagonal
pivot of the graph proof is forced to be its last possible value. -/

namespace Erdos1020.Rigidity
open Finset Twin GraphChord
variable {k n : ℕ}

private lemma force_last {i j : ℕ} (nk : n = 2*k-1)
    (hi : 1 ≤ i) (ik : i < k) (hj : j = n-i)
    (eq : ((n-i).choose 2 - (j-i).choose 2)*2 ≤ k*i) : i = k-1 := by
  let z := j-i-1
  have p : n-i = z+1+i := by unfold z; omega
  have q : j-i = z+1 := by unfold z; omega
  rw [Nat.sub_mul,twice,twice,p,q,show z+1+i-1 = z+i by omega,Nat.add_sub_cancel] at eq
  have le : (z+1+i)*(z+i) ≤ k*i+(z+1)*z := Nat.sub_le_iff_le_add.mp eq
  apply le_antisymm (by omega)
  by_contra! h
  have gt := Nat.mul_lt_mul_of_pos_right (show k < 2*(z+1)+i-1 by omega) hi
  have e : 2*(z+1)+i-1 = 2*z+1+i := by omega
  rw [e] at gt
  nlinarith only [le,gt]

theorem graph_tight (hk : 2 ≤ k) (pop : n = k*2-1) : TightChord k 2 n := by
  classical
  intro G H sh ug _ sub line
  have nk : n = 2*k-1 := by omega
  have cap : n-(k-1) = k := by omega
  have star_eq : star n (k-1) (2-1) = k-1 := by
    change n.choose 1 - (n-(k-1)).choose 1 = k-1
    rw [cap,Nat.choose_one_right,Nat.choose_one_right]
    omega
  rw [cap,star_eq] at line
  by_cases emp : H = ∅
  · rw [emp,card_empty,zero_mul,add_zero] at line
    apply Or.inl
    apply eq_of_subset_of_card_le (fun _ m => in_layer.mpr (ug _ m))
    rw [layer_size]
    exact Nat.le_of_mul_le_mul_right line.ge (by omega)
  have uh : ∀ X ∈ H, X.card = 1 := fun _ h => in_layer.mp (mem_filter.mp (sub h)).1
  have ins : Completes G H := fun _ h => (mem_filter.mp (sub h)).2.1
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨w,rfl⟩ := card_eq_one.mp (uh _ ha)
  obtain ⟨i,j,hi,ik,hj,miss⟩ := pivot nk sh w (mem_filter.mp (sub ha)).2.2
  have ij : i < j := by omega
  have limit := first sh ins uh ij miss
  have rect := rectangle sh ug ij miss
  have exact_two : G.card*2+k*H.card = n.choose 2*2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < k-1 by omega)
    linarith only [congrArg (· * 2) line,congrArg (H.card * ·) (twice k)]
  have fit : ((n-i.val).choose 2-(j.val-i.val).choose 2)*2 ≤ k*i.val := by
    have := Nat.mul_le_mul_left k limit
    omega
  have edge := force_last nk hi ik hj fit
  apply Or.inr
  apply Covered.full _ ug
  · change star n (k-1) 2 ≤ G.card
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k-1 by omega)
    have split := star_split n (k-1) 2
    rw [cap] at split
    rw [edge] at limit
    linarith only [line,Nat.mul_le_mul_right (k.choose 2) limit,
      congrArg (· * (k-1)) split]
  refine ⟨Iio i,by rw [Fin.card_Iio,edge],?_⟩
  intro X hx dis
  obtain ⟨a,b,ab,rfl⟩ := sorted (ug _ hx)
  have ia : i ≤ a := le_of_not_gt (fun e => disjoint_left.mp dis (by simp) (mem_Iio.mpr e))
  exact miss (lower sh ij ab ia (by omega) hx)

theorem graph (hk : 3 ≤ k) (pop : k*2 ≤ n) : Statement n k 2 :=
  transfer hk le_rfl pop (ls_graph k (by omega)) (graph_tight (by omega) rfl)

/-- The outstanding sharpness hypothesis concerns only higher ranks.
It is enough to classify the initial upper layer on the equality line. -/
theorem all_ranks (step : ChordExclusion) (base : ThreeExclusion)
    (sharp : ∀ k r : ℕ, 3 ≤ k → 3 ≤ r → TightChord k r (k*r-1))
    {r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Model k r F := by
  refine conditional step base ?_ hk hr pop
  intro s j hs hj
  rcases hj.eq_or_lt with rfl | lt
  · exact graph_tight (by omega) rfl
  exact sharp s j hs lt

#print axioms all_ranks
#print axioms graph_tight
#print axioms graph
end Erdos1020.Rigidity
