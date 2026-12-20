import Erdos1020General.ShiftRigidity
import Erdos1020General.EqualityTower
import Erdos1020General.ChordStep

/-! Equality for arbitrary families follows from the sharp inequality
and the classification of just the first deletion at equality. -/

namespace Erdos1020.Rigidity
open Finset Twin
variable {n k r d : ℕ}

theorem shifted (hk : 2 ≤ k) (hn : k*(d+2) ≤ n+1)
    (ls : LSStatement k (d+2)) (tight : TightChord k (d+2) (k*(d+2)-1))
    (F : Family (n+1)) (sh : IsLeftShifted F) (u : ∀ X ∈ F, X.card = d+2)
    (free : ¬ F.HasHypergraphMatching k) (same : F.card = emcBound (n+1) (d+2) k) :
    Model k (d+2) F := by
  let q := k*(d+2)-1
  have room : d+2 ≤ q-(k-1) := ChordCut.room hk (by omega) rfl
  have hq : q ≤ n := by unfold q; omega
  obtain ⟨c,p,_,a,b,e⟩ := tower_exact hk rfl room ls tight hq F sh u free
  have lo : q.choose (d+2) ≤ F.card ∧ star (n+1) (k-1) (d+2) ≤ F.card := by
    rw [same,emcBound,Nat.mul_comm (d+2) k,show n+1-k+1 = n+1-(k-1) by omega]
    exact ⟨le_max_left _ _,le_max_right _ _⟩
  have eq := le_antisymm (combine (by omega) a b)
    (by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left c lo.1) (Nat.mul_le_mul_left p lo.2))
  exact (e eq).imp And.right And.right

theorem transfer (hk : 3 ≤ k) (hr : 2 ≤ r) (pop : k*r ≤ n)
    (ls : LSStatement k r) (tight : TightChord k r (k*r-1)) : Statement n k r := by
  apply from_shifted (reverse hk hr pop)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 2] at *
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n ≠ 0 from (lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) pop).ne')
  exact shifted (by omega) pop ls tight

theorem singletons (F : Family n) (u : ∀ X ∈ F, X.card = 1) (eq : F.card = k-1) :
    Clique (k-1) 1 F := by
  let S := F.biUnion id
  have e (i : Fin n) : i ∈ S ↔ ({i} : Finset (Fin n)) ∈ F := by
    constructor
    · intro h
      obtain ⟨X,hx,xi⟩ := mem_biUnion.mp h
      obtain ⟨j,rfl⟩ := card_eq_one.mp (u X hx)
      have := mem_singleton.mp xi
      exact this.symm ▸ hx
    exact fun h => mem_biUnion.mpr ⟨_,h,mem_singleton_self _⟩
  have name : F = S.powersetCard 1 := by
    ext X
    rw [mem_powersetCard]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := card_eq_one.mp (u X h)
      exact ⟨singleton_subset_iff.mpr ((e i).mpr h),card_singleton _⟩
    rintro ⟨sub,sz⟩
    obtain ⟨i,rfl⟩ := card_eq_one.mp sz
    exact (e i).mp (singleton_subset_iff.mp sub)
  rw [name,card_powersetCard,Nat.choose_one_right] at eq
  exact ⟨S,eq,fun X => by rw [name,mem_powersetCard]⟩

theorem rank_one (hk : 1 ≤ k) (hn : k ≤ n) : Statement n k 1 := by
  intro F u _ eq
  rw [emcBound,Nat.one_mul,Nat.choose_one_right,Nat.choose_one_right,
    Nat.choose_one_right,show n-(n-k+1) = k-1 by omega,max_self] at eq
  exact .inl (by simpa using singletons F u eq)

theorem conditional (step : ChordExclusion) (base : ThreeExclusion)
    (local_eq : ∀ k r : ℕ, 3 ≤ k → 2 ≤ r → TightChord k r (k*r-1))
    (hk : 3 ≤ k) (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Model k r F := by
  intro F u free eq
  rw [step.matching base r k hr (by omega) n (by rw [Nat.mul_comm]; omega)] at eq
  rcases hr.eq_or_lt with rfl | lt
  · exact rank_one (by omega) (by omega) _ u free eq
  exact transfer hk lt pop (step.chord base k r (by omega) lt) (local_eq k r hk lt) _ u free eq

#print axioms shifted
#print axioms transfer
#print axioms rank_one
#print axioms conditional
end Erdos1020.Rigidity
