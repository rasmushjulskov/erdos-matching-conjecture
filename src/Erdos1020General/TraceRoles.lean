import Erdos1020General.TraceLink
import Erdos1020General.SelectorAverage

/-! A table of roles labelled by c, with remaining ordinary points e.
This applies both after an exterior row and at a single exterior label. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q k d : ℕ} {G L : Family n} {c : Fin k ↪ Fin n} {e : Fin q ↪ Fin n}

def eraseLast (Y : Row (q+1)) : Row q := univ.filter (fun i => i.castSucc ∈ Y)

def rowAt (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (i : Fin k) (X : Row q) :=
  insert (c i) (X.map e)

def roles (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (G L : Family n) : Selector.Roles q k :=
  fun i Y => rowAt c e i (eraseLast Y) ∈ (if Fin.last q ∈ Y then L else G)

def Separate (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) := ∀ i j, c i ≠ e j

def territory (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) := univ.map c ∪ univ.map e

def Safe (c : Fin k ↪ Fin n) (e : Fin q ↪ Fin n) (G L : Family n) :=
  ∀ Y ∈ L, Y ⊆ territory c e →
    ¬ (G.filter fun X => Disjoint X Y ∧ X ⊆ territory c e).HasHypergraphMatching (k-1)

@[simp] theorem eraseLast_lift (t : Bool) (X : Row q) :
    eraseLast (Twin.liftEdge t X) = X := by
  ext i
  simp [eraseLast]

@[simp] theorem roles_upper (i : Fin k) (X : Row q) :
    roles c e G L i (Twin.liftEdge false X) ↔ rowAt c e i X ∈ G := by
  simp only [roles,eraseLast_lift,ite_eq_right (by simp [Twin.liftEdge] :
    Fin.last q ∉ Twin.liftEdge false X)]

@[simp] theorem roles_lower (i : Fin k) (X : Row q) :
    roles c e G L i (Twin.liftEdge true X) ↔ rowAt c e i X ∈ L := by
  simp only [roles,eraseLast_lift,ite_eq_left (by simp [Twin.liftEdge] :
    Fin.last q ∈ Twin.liftEdge true X)]

theorem Separate.fresh (s : Separate c e) (i : Fin k) (X : Row q) : c i ∉ X.map e := by
  intro h
  obtain ⟨j,_,hj⟩ := mem_map.mp h
  exact s i j hj.symm

theorem rowAt_sub (i : Fin k) (X : Row q) : rowAt c e i X ⊆ territory c e :=
  insert_subset (mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
    ((map_subset_map.mpr (subset_univ _)).trans subset_union_right)

theorem Separate.inserts (s : Separate c e) (ins : Twin.Completes G L) :
    Selector.Inserts (roles c e G L) := by
  intro i Y hy last a off
  induction a using Fin.lastCases with
  | last => exact (off last).elim
  | cast j =>
    have new : Fin.last q ∉ insert j.castSucc (Y.erase (Fin.last q)) := by
      simp [(Fin.castSucc_lt_last j).ne.symm]
    have strip : eraseLast (insert j.castSucc (Y.erase (Fin.last q))) = insert j (eraseLast Y) := by
      ext l
      simp [eraseLast]
    rw [roles,ite_eq_left last] at hy
    rw [roles,ite_eq_right new,strip,rowAt,map_insert,insert_comm]
    apply ins _ hy
    simp [rowAt,(s i j).symm,eraseLast,off]

theorem Separate.pair (s : Separate c e) {X : Fin k → Row (q+1)}
    (dis : Pairwise fun i j => Disjoint (X i) (X j)) :
    Pairwise fun i j => Disjoint (rowAt c e i (eraseLast (X i)))
      (rowAt c e j (eraseLast (X j))) := by
  intro i j ne
  refine disjoint_insert_left.mpr ⟨by simp [rowAt,c.injective.ne ne,s.fresh],
    disjoint_insert_right.mpr ⟨s.fresh _ _,?_⟩⟩
  apply disjoint_left.mpr
  intro a hi hj
  obtain ⟨b,hb,rfl⟩ := mem_map.mp hi
  obtain ⟨v,hv,eq⟩ := mem_map.mp hj
  obtain rfl := e.injective eq
  exact disjoint_left.mp (dis ne) (mem_filter.mp hb).2 (mem_filter.mp hv).2

theorem last_in (pop : q+1 = k*(d+1)) (X : Fin k → Row (q+1))
    (num : ∀ i, (X i).card = d+1) (dis : Pairwise fun i j => Disjoint (X i) (X j)) :
    ∃ i, Fin.last q ∈ X i := by
  have full : univ.biUnion X = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_biUnion (fun _ _ _ _ ne => dis ne),sum_const_nat (fun i _ => num i),
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,pop]
  have z : Fin.last q ∈ univ.biUnion X := full.symm ▸ mem_univ _
  simpa using mem_biUnion.mp z

theorem Separate.cross (s : Separate c e) (safe : Safe c e G L) (pop : q+1 = k*(d+1)) :
    Selector.CrossDependent d (roles c e G L) := by
  intro X hx dis
  obtain ⟨j,hj⟩ := last_in pop X (fun i => (hx i).1) dis
  let Y := fun i => rowAt c e i (eraseLast (X i))
  have ok : Y j ∈ L := by simpa [roles,hj,Y] using (hx j).2
  have pair : Pairwise fun a b => Disjoint (Y a) (Y b) := s.pair dis
  have inj : Function.Injective Y := by
    intro a b h
    by_contra ne
    have mem : c a ∈ Y a := mem_insert_self _ _
    exact disjoint_left.mp (pair ne) mem (h ▸ mem)
  apply safe _ ok (rowAt_sub _ _)
  refine ⟨(univ.erase j).image Y,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have ne := (mem_erase.mp hi).1
    have off : Fin.last q ∉ X i := fun hit => disjoint_left.mp (dis ne) hit hj
    exact mem_filter.mpr ⟨by simpa [roles,off,Y] using (hx i).2,pair ne,rowAt_sub _ _⟩
  · rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  intro a ha b hb ne
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb
  exact pair fun h => ne (congrArg Y h)

#print axioms Separate.inserts
#print axioms Separate.cross
end Erdos1020.Slice.Traces
