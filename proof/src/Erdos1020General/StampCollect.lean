import Erdos1020General.StampCuts

/-! Assemble independent numerical results in small contiguous lists.
Only equality with the verifier's own enumeration lets a list discharge a group. -/

namespace Erdos1020.Stamp.Pieces
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad Pocket

variable {a : Wire.Area} {z : Region} {p : Spot} {u v : List Spot} {B : Builder}

/-- All pieces in this particular list meet the supplied requirement. -/
def All (R : Spot → Prop) (l : List Spot) := ∀ p ∈ l, R p

namespace All
variable {R S : Spot → Prop}

theorem empty : All R [] := by simp [All]

theorem single (h : R p) : All R [p] := by simpa [All]

theorem cons (h : R p) (e : All R u) : All R (p::u) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|g
  · exact h
  exact e q g

theorem join (h : All R u) (e : All R v) : All R (u++v) := by
  intro q hq
  exact (List.mem_append.mp hq).elim (h q) (e q)

theorem map (h : All R u) (e : ∀ p, R p → S p) : All S u := fun p hp => e _ (h p hp)
theorem filtered {f : Spot → Bool} (h : All (fun p => f p = true → R p) u) :
    All R (u.filter f) := by
  intro p hp
  obtain ⟨e,g⟩ := List.mem_filter.mp hp
  exact h p e g

theorem merge {f : Spot → Bool} (l : All R (u.filter f)) (r : All R (v.filter f)) :
    All R ((u ++ v).filter f) := by
  rw [List.filter_append]
  exact join l r
end All

abbrev Roster := Wire.Area → Region → List Spot
def Exact (r : Roster) := ∀ z, z ≠ Region.high → ∀ a, group z a = r a z

/-- Every hint of this table may be supplied by a separate proof file. -/
def Reads (t : Table) (p : Spot) := ∃ b, (t.read p b).passes = true

theorem read_one {b : ByteArray} {t : Table} (h : (t.read p b).passes = true) :
    Reads t p := ⟨b,h⟩

def Bytes (r : Roster) (b : Builder) := ∀ z, z ≠ Region.high → ∀ a,
  ∃ t, b a z = some t ∧ All (Reads t) (r a z)

variable {r : Roster}

theorem success (h : Exact r) (g : Bytes r B) : Success B := by
  intro z hz a
  rw [h z hz a]
  exact g z hz a

theorem exact_bytes (h : Exact r) : Bytes r B ↔ Success B := by
  refine ⟨success h,?_⟩
  intro g z hz a
  rw [← h z hz a]
  exact g z hz a

theorem assemble (h : Exact r) (g : Bytes r setup) : ∃ w, verify w = true :=
  (original.mp (success h g)).assemble

noncomputable section

def applicable (z : Region) (p : Spot) :=
  keep z p && !(Shorter.pick z p) && !(Shorter.skip33 p)

def Active (c : Trim.Chart) (z : Region) (p : Spot) :=
  applicable z p && Trim.retain c z p

def Reduced (c : Trim.Chart) (r : Roster) :=
  ∀ z, z ≠ Region.high → ∀ a, All (Done z) ((r a z).filter (Active c z))

def TestsAt (l : Atlas.Layouts) (a : Wire.Area) (z : Region) (p : Spot) :=
  ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Strict m r z (l (Atlas.root a z) z)

def Signs (l : Atlas.Layouts) (c : Trim.Chart) (r : Roster) :=
  ∀ z, z ≠ Region.high → ∀ a, All (TestsAt l a z) ((r a z).filter (Active c z))

theorem resolve {c : Trim.Chart} (h : Exact r) (g : Reduced c r) : Trim.Tests c := by
  intro z hz p hp
  obtain ⟨hp,e⟩ := List.mem_filter.mp hp
  obtain ⟨hp,d⟩ := List.mem_filter.mp hp
  obtain ⟨hp,b⟩ := List.mem_filter.mp hp
  obtain ⟨hp,w⟩ := List.mem_filter.mp hp
  apply g z hz p.area p
  rw [← h z hz]
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hp,by simp⟩,by simp [Active,applicable,w,b,d,e]⟩

theorem solved {c : Trim.Chart} (h : Exact r) (a : Trim.Proven c) (g : Reduced c r) :
    AnalyticInput :=
  Trim.solve a (resolve h g)

theorem use_tables {l : Atlas.Layouts} {c : Trim.Chart} (h : Exact r)
    (t : Atlas.Correct l) (g : Signs l c r) : Reduced c r := by
  intro z hz a p hp
  have e := (List.mem_filter.mp hp).1
  rw [← h z hz a] at e
  have eq : p.area = a := of_decide_eq_true (List.mem_filter.mp e).2
  subst a
  exact Aligned.done (t.aligned p.area hz) (g z hz p.area p hp)

end

#print axioms All.join
#print axioms assemble
#print axioms solved
#print axioms use_tables
end Erdos1020.Stamp.Pieces
