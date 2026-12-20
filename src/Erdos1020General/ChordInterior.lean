import Erdos1020General.ChordMass

/-! Any crossing lies strictly between the two endpoint densities,
even if the exact interpolation assigns zero to its last row. -/

namespace Erdos1020
open Finset Twin
variable {k r n : ℕ}

theorem matching_on (U : Finset (Fin n)) (hr : 1 ≤ r) (room : k*r ≤ U.card) :
    (U.powersetCard r).HasHypergraphMatching k := by
  induction k generalizing U with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    rw [Nat.succ_mul] at room
    obtain ⟨a,ma,sa⟩ := exists_subset_card_eq (by omega : r ≤ U.card)
    obtain ⟨M,sub,num,pair⟩ := ih (U \ a) (by rw [card_sdiff_of_subset ma,sa]; omega)
    have info {X} (m : X ∈ M) : X ⊆ U ∧ Disjoint X a :=
      subset_sdiff.mp (mem_powersetCard.mp (sub m)).1
    have out : a ∉ M := by
      intro h
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < a.card)
      exact disjoint_left.mp (info h).2 hx hx
    refine ⟨insert a M, ?_, by rw [card_insert_of_notMem out,num], ?_⟩
    · refine insert_subset (mem_powersetCard.mpr ⟨ma,sa⟩) ?_
      exact fun X m => mem_powersetCard.mpr ⟨(info m).1,(mem_powersetCard.mp (sub m)).2⟩
    intro X hx Y hy ne
    rcases mem_insert.mp hx with rfl | m <;> rcases mem_insert.mp hy with rfl | l
    · exact (ne rfl).elim
    · exact (info l).2.symm
    · exact (info m).2
    exact pair m l ne

namespace ChordCut

lemma strict_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    avoidance n k (r-1) < 1 := by
  have room := room hk hr pop
  have nr : r-1 ≤ n := by omega
  apply (div_lt_one (show (0 : ℚ) < n.choose (r-1) by exact_mod_cast Nat.choose_pos nr)).mpr
  have grow : (n-(k-1)).choose (r-1) < n.choose (r-1) := by
    refine lt_of_lt_of_le ?_ (Nat.choose_le_choose _ (show n-(k-1)+1 ≤ n by omega))
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero => omega
      | succ r =>
        rw [Nat.succ_sub_one,Nat.choose_succ_succ]
        exact Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
  exact_mod_cast grow

lemma ratios (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    (r : ℚ) * avoidance n k r = (r-1 : ℚ)*avoidance n k (r-1) := by
  have nr : r ≤ n := (room hk hr pop).trans (Nat.sub_le _ _)
  have size : r-1+1 = r := by omega
  have cap : n-(r-1) = (k-1)*r := by rw [Nat.sub_mul,one_mul]; omega
  have spare : n-(k-1)-(r-1) = (k-1)*(r-1) := by rw [Nat.mul_sub,← cap,Nat.mul_one]; omega
  have tall := Nat.choose_succ_right_eq n (r-1)
  have short := Nat.choose_succ_right_eq (n-(k-1)) (r-1)
  rw [size,cap,← Nat.mul_assoc] at tall
  rw [size,spare,← Nat.mul_assoc] at short
  have main := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) tall
  have a : (0 : ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos nr
  have b : (0 : ℚ) < n.choose (r-1) := by exact_mod_cast Nat.choose_pos (show r-1 ≤ n by omega)
  have cross : r * (n-(k-1)).choose r * n.choose (r-1) =
      n.choose r * (r-1) * (n-(k-1)).choose (r-1) := by
    rw [Nat.mul_comm r,short,main]
    ac_rfl
  unfold avoidance
  rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub (by omega : 1 ≤ r)]
  field_simp
  exact_mod_cast cross

variable (c : ChordCut k r n)

theorem nonfull (hr : 2 ≤ r) (pop : n = k*r-1) :
    c.G.card < n.choose r := by
  classical
  have sub : c.G ⊆ layer n r := fun _ h => in_layer.mpr (c.uniform _ h)
  by_contra! h
  have full := eq_of_subset_of_card_le sub (by rwa [layer_size])
  obtain ⟨hy,_,free⟩ := mem_filter.mp (c.sub c.mem)
  have sz := in_layer.mp hy
  have room : (k-1)*r ≤ c.Yᶜ.card := by
    rw [card_compl,Fintype.card_fin,Nat.sub_mul,one_mul]
    omega
  obtain ⟨M,small,num,dis⟩ := matching_on c.Yᶜ (by omega : 1 ≤ r) room
  apply free
  refine ⟨M,?_,num,dis⟩
  intro X hx
  obtain ⟨inc,card⟩ := mem_powersetCard.mp (small hx)
  exact mem_filter.mpr ⟨by rw [full]; exact in_layer.mpr card,
    (subset_compl_iff_disjoint_left.mp inc).symm⟩

theorem interior (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = k*r-1) :
    1-avoidance n k r < c.g ∧ c.g < 1 ∧ 0 < c.h ∧ c.h < 1-avoidance n k (r-1) ∧
    avoidance n k (r-1) / r < c.g-c.h := by
  have nr : r ≤ n := (room hk hr pop).trans (Nat.sub_le _ _)
  have a : (0 : ℚ) < n.choose r := by exact_mod_cast Nat.choose_pos nr
  have b : (0 : ℚ) < (n-(k-1)).choose r := by exact_mod_cast Nat.choose_pos (room hk hr pop)
  have d : 0 < avoidance n k r := div_pos b a
  have e := sub_pos.mpr (strict_lower hk hr pop)
  have gt : 1-avoidance n k r < c.g := by
    have m := c.upper_excess hk hr pop
    unfold Twin.star at m
    unfold g avoidance
    rw [one_sub_div a.ne']
    exact (div_lt_div_iff_of_pos_right a).mpr (by
      rw [← Nat.cast_sub (Nat.choose_le_choose _ (Nat.sub_le _ _))]
      exact_mod_cast m)
  have lt : c.g < 1 := (div_lt_one a).mpr (by exact_mod_cast c.nonfull hr pop)
  have eq := c.affine hk hr pop
  have pos : 0 < c.h := by
    apply pos_of_mul_pos_right _ d.le
    linarith only [eq,mul_pos e (sub_pos.mpr lt)]
  have strict : c.h < 1-avoidance n k (r-1) := by
    apply lt_of_mul_lt_mul_left _ d.le
    linarith only [eq,mul_lt_mul_of_pos_left gt e]
  refine ⟨gt,lt,pos,strict,?_⟩
  have rpos : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  apply (div_lt_iff₀ rpos).mpr
  linarith only [ratios hk hr pop,mul_lt_mul_of_pos_left gt rpos,
                  mul_lt_mul_of_pos_left strict rpos]

#print axioms ratios
#print axioms nonfull
#print axioms interior
end ChordCut
end Erdos1020
