import Erdos1020General.SignWitnessDyadCover

/-! A small reflection check for the exact archived
coordinate list. Equality here is structural, before interpretation as
a pair of reciprocal intervals. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad Erdos1020.Domains

def label : Spot → List ℕ
  | .fixed m r => [0,m,r]
  | .horizontal r x => [1,r,x.a,x.b,x.c,x.d]
  | .vertical m y => [2,m,y.a,y.b,y.c,y.d]
  | .corner x y => [3,x.a,x.b,x.c,x.d,y.a,y.b,y.c,y.d]

theorem label_inj : Function.Injective label := by
  intro p q e
  cases p <;> cases q <;> simp [label] at e
  · obtain ⟨rfl,rfl⟩ := e
    rfl
  · rename_i r x t y
    cases x; cases y
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    rfl
  · rename_i m x j y
    cases x; cases y
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := e
    rfl
  · rename_i x y u v
    cases x; cases y; cases u; cases v
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := e
    rfl

def listed (z : Region) (p : Spot) := (roster z).any (fun q => decide (label q = label p))

theorem member {z : Region} {p : Spot} (h : listed z p = true) : p ∈ group z p.area := by
  obtain ⟨q,hq,e⟩ := List.any_eq_true.mp h
  have eq : q = p := label_inj (of_decide_eq_true e)
  subst q
  exact List.mem_filter.mpr ⟨hq,by simp⟩

#print axioms label_inj
#print axioms member
end Erdos1020.Slice.SignWitness.Replay.Series
