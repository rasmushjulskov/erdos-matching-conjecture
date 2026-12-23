import Erdos1020General.StampReceipt

/-! A job is indexed by its position in the issued queue. Only the region and
the spot affect the assertion. The digest identifies the original witness,
and the ordinal records its position in region order. -/
namespace Erdos1020.Stamp.Dispatch
open Erdos1020.Domains Slice Slice.Traces.Moments Dyad

structure Job where
  region : Region
  spot : Spot
  digest : ℕ
  ordinal : ℕ

abbrev Queue := ℕ → Job

def Job.address (t : Job) := (t.region,t.spot)

def length : ℕ := 4609
def first : ℕ := 4274

variable {l : Atlas.Layouts} {q : Queue} {u v w i : ℕ}

def Sign (l : Atlas.Layouts) (q : Queue) (i : ℕ) : Prop :=
  Receipt l (q i).region (q i).spot

def Batch (l : Atlas.Layouts) (q : Queue) (u v : ℕ) : Prop :=
  ∀ i, u ≤ i → i < v → Sign l q i

def All (l : Atlas.Layouts) (q : Queue) : Prop :=
  ∀ i, i < length → Sign l q i

theorem Batch.one (s : Sign l q i) : Batch l q i (i+1) := by
  intro j hj hj'
  have e : j = i := Nat.le_antisymm (Nat.le_of_lt_succ hj') hj
  subst j
  exact @s

theorem Batch.join (a : Batch l q u v) (b : Batch l q v w) : Batch l q u w := by
  intro j hj hj'
  rcases Nat.lt_or_ge j v with h | h
  · exact a j hj h
  · exact b j h hj'

theorem split : All l q ↔ Batch l q 0 first ∧ Batch l q first length := by
  constructor
  · intro h
    exact ⟨fun i _ hi => h i (Nat.lt_trans hi (by decide)), fun i _ hi => h i hi⟩
  · rintro ⟨a,b⟩ i hi
    exact a.join b i (Nat.zero_le _) hi

#print axioms Batch.one
#print axioms Batch.join
#print axioms split
end Erdos1020.Stamp.Dispatch
