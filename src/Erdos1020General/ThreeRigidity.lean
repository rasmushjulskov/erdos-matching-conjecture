import Erdos1020General.ThreeBlock

/-! Recover the three-row equality classification from the four
degree-zero patterns. All arguments after that input are combinatorial. -/

namespace Erdos1020.ThreePatterns
open Finset Twin Rigidity
variable {n d : ℕ} {G H : Family n} {u v w : Fin n} {X Y : Finset (Fin n)}

def Universal (d : ℕ) (G : Family n) (i : Fin n) : Prop :=
  ∀ Z : Finset (Fin n), Z.card = d+1 → i ∈ Z → Z ∈ G

lemma both (gu : Universal d G u) (gv : Universal d G v)
    (cy : Y.card = d) (uy : u ∉ Y) (vy : v ∉ Y) : 2 ≤ score G H u v Y := by
  have a := gu (insert u Y) (by rw [card_insert_of_notMem uy,cy]) (mem_insert_self _ _)
  have b := gv (insert v Y) (by rw [card_insert_of_notMem vy,cy]) (mem_insert_self _ _)
  simp only [score,ite_eq_left a,ite_eq_left b]
  split <;> omega

/-- Two universal labels cannot both be off a lower member. -/
lemma two_spares (pop : n = 3*(d+1)-1) (pat : Patterns d G H) (ne : u ≠ v)
    (gu : Universal d G u) (gv : Universal d G v) (cy : Y.card = d)
    (uy : u ∉ Y) (vy : v ∉ Y) : Y ∉ H := by
  intro hy
  let Z := insert u Y
  have cz : Z.card = d+1 := by unfold Z; rw [card_insert_of_notMem uy,cy]
  have vz : v ∉ Z := by simp [Z,ne.symm,vy]
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq
    (show d ≤ (insert v Z)ᶜ.card by
      rw [card_compl,Fintype.card_fin,card_insert_of_notMem vz,cz]; omega)
  obtain ⟨vb,zb⟩ := disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp hb)
  obtain ⟨C,cc,zc,vc,bc⟩ := third pop cz vz cb vb zb
  obtain ⟨ub,yb⟩ := disjoint_insert_left.mp zb
  obtain ⟨uc,yc⟩ := disjoint_insert_left.mp zc
  have p := pat u v Y B C ne cy cb cc uy ub uc vy vb vc yb yc bc
  have sa : score G H u v Y = 3 := by simp [score,hy]
  have sb := both (H := H) gu gv cb ub vb
  have sc := both (H := H) gu gv cc uc vc
  unfold allowed at p
  omega

theorem cover (pop : n = 3*(d+1)-1) (hd : 1 ≤ d) (sh : IsLeftShifted G)
    (ug : ∀ X ∈ G, X.card = d+1) (ins : Completes G H) (pat : Patterns d G H)
    (cx : X.card = d+1) (miss : X ∉ G) : Covered 3 G := by
  by_contra un
  let w : Fin n := ⟨0,by omega⟩
  let u : Fin n := ⟨1,by omega⟩
  let v : Fin n := ⟨2,by omega⟩
  have ne : u ≠ v := by simp [u,v]
  have one := single pop sh ins pat
  have gw : Universal d G w := fun _ h => first_three (by omega) sh ug one un (by simp [w]) h
  have gu : Universal d G u := fun _ h => first_three (by omega) sh ug one un (by simp [u]) h
  have gv : Universal d G v := fun _ h => first_three (by omega) sh ug one un (by simp [v]) h
  have wx : w ∉ X := fun m => miss (gw _ cx m)
  have ux : u ∉ X := fun m => miss (gu _ cx m)
  have vx : v ∉ X := fun m => miss (gv _ cx m)
  let W := (insert u (insert v X))ᶜ
  have sw : {w} ⊆ W := singleton_subset_iff.mpr (by simp [W,wx,u,v,w])
  have room : d ≤ W.card := by
    unfold W
    rw [card_compl,Fintype.card_fin,card_insert_of_notMem (by simp [ne,ux]),
      card_insert_of_notMem vx,cx]
    omega
  obtain ⟨Y,ws,ys,cy⟩ := exists_subsuperset_card_eq sw (by simpa) room
  have wy := singleton_subset_iff.mp ws
  obtain ⟨uy,h⟩ := disjoint_insert_left.mp (subset_compl_iff_disjoint_left.mp ys)
  obtain ⟨vy,xy⟩ := disjoint_insert_left.mp h
  have no := two_spares pop pat ne gu gv cy uy vy
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
  apply absent_tail pop sh ins pat cx miss hi cy xy no
  exact gw _ (by rw [card_insert_of_notMem (disjoint_left.mp xy hi),cy]) (mem_insert_of_mem wy)

lemma large (pop : n = 3*(d+1)-1) (hd : 1 ≤ d) (ug : ∀ X ∈ G, X.card = d+1)
    (sub : H ⊆ eligible 3 (d+1) G)
    (eq : G.card*star n 2 d + H.card*(n-2).choose (d+1) = n.choose (d+1)*star n 2 d) :
    starSize 3 n (d+1) ≤ G.card := by
  by_contra! h
  have less : G.card < star n 2 (d+1) := h
  have ub := ChordCut.to_star (k := 3) (r := d+1) (by decide) (by omega) pop ug sub less.le
  have pos : 0 < star n 2 d := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    have h := Nat.choose_le_choose (j+1) (show n-2+1 ≤ n by omega)
    rw [Nat.choose_succ_succ'] at h
    exact Nat.sub_pos_of_lt ((Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))).trans_le h)
  have inc : H.card ≤ star n 2 d := ub
  have m := Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right less pos)
    (Nat.mul_le_mul_right ((n-2).choose (d+1)) inc)
  rw [Nat.mul_comm (star n 2 d),← Nat.add_mul,star_split] at m
  exact m.ne eq

theorem tight (a : AtThree) (pop : n = 3*(d+1)-1) (hd : 2 ≤ d) :
    TightChord 3 (d+1) n := by
  classical
  intro G H sh ug hh sub eq
  by_cases full : layer n (d+1) ⊆ G
  · exact .inl (Subset.antisymm (fun _ m => in_layer.mpr (ug _ m)) full)
  obtain ⟨X,hx,miss⟩ := not_subset.mp full
  have ins : Completes G H := fun _ h => (mem_filter.mp (sub h)).2.1
  have pat := a n d pop hd G H sh ug hh sub eq
  exact .inr ((cover pop (by omega) sh ug ins pat (in_layer.mp hx) miss).full ug
    (large pop (by omega) ug sub eq))

/-- Together with the general matching inputs, only the four patterns
at three rows and classification at the higher step remain. -/
theorem classification (step : ChordExclusion) (base : ThreeExclusion) (a : AtThree)
    (sharp : ∀ k r : ℕ, 4 ≤ k → 3 ≤ r →
      LSStatement (k-1) r → LSStatement k (r-1) → LSStatement (k-1) (r-1) →
      TightChord k r (k*r-1)) {k r : ℕ} (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Model k r F := by
  refine all_ranks step base ?_ hk hr pop
  intro s j hs hj
  rcases hs.eq_or_lt with rfl | lt
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact tight a rfl (by omega)
  apply sharp s j lt hj <;> apply step.chord base <;> omega

#print axioms classification
#print axioms two_spares
#print axioms cover
#print axioms tight
end Erdos1020.ThreePatterns
