import Erdos1020General.TripleTight
import Erdos1020General.PocketTarget
import Erdos1020General.PairAll

/-! Drop the entire point k=r=3. Five of its six regions remained. -/
namespace Erdos1020.Pocket.Shorter
open Erdos1020.Domains Slice Slice.Traces Slice.Traces.Moments Dyad
variable {n k r : ℕ} {z : Region} {p : Spot}

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000

theorem done_of_excludes {m : ℕ} (e : Excludes (m+1) r) :
    Done z (.fixed m r) := by
  intro i j _ _ h u a
  obtain ⟨rfl,rfl⟩ := h
  exact e _ _ a.loss

theorem all33 : Done z (.fixed 2 3) := done_of_excludes Triples.clear33

def skip33 : Spot → Bool
  | .fixed m r => decide (m = 2 ∧ r = 3)
  | _ => false

theorem skip33_eq : skip33 p = true ↔ p = .fixed 2 3 := by
  cases p <;> simp [skip33]

def todo (z : Region) := (rest z).filter (fun p => !(skip33 p))

theorem cnt1 : (todo .low).length = 1229 := by decide +kernel
theorem cnt2 : (todo .middle).length = 993 := by decide +kernel
theorem cnt3 : (todo .far).length = 975 := by decide +kernel
theorem cnt4 : (todo .small).length = 748 := by decide +kernel
theorem cnt5 : (todo .medium).length = 1196 := by decide +kernel
theorem cnt6 : (todo .large).length = 900 := by decide +kernel

theorem total : (zones.flatMap todo).length = 6041 := by
  simp only [zones,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil,
    cnt1,cnt2,cnt3,cnt4,cnt5,cnt6]

def Tests := ∀ z, z ≠ Region.high → ∀ p ∈ todo z, Done z p

theorem Tests.complete (h : Tests) : Test := by
  intro z hz p hp
  cases q : skip33 p with
  | true =>
    obtain rfl := skip33_eq.mp q
    exact all33
  | false => exact h z hz p (List.mem_filter.mpr ⟨hp,by simp [q]⟩)

def verifyRest (w : Region → Spot → ByteArray) : Bool :=
  zones.all fun z => areas.all fun a =>
    match setup a z with
    | none => false
    | some t => (group z a).all fun p =>
        !(keep z p) || pick z p || skip33 p || (t.read p (w z p)).passes

theorem accepted {w : Region → Spot → ByteArray} (ok : verifyRest w = true) : Tests := by
  intro z hz p hp
  have v : z ∈ zones := by cases z <;> first | contradiction | simp [zones]
  have u : p.area ∈ areas := by cases p.area <;> simp [areas]
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok z v) p.area u
  split at e
  · contradiction
  rename_i t cfg
  obtain ⟨mem,e33⟩ := List.mem_filter.mp hp
  obtain ⟨mem,e53⟩ := List.mem_filter.mp mem
  obtain ⟨mem,yes⟩ := List.mem_filter.mp mem
  have f := List.all_eq_true.mp e p (List.mem_filter.mpr ⟨mem,by simp⟩)
  simp at e33 e53
  exact done_of_bytes (b := w z p) cfg (by simpa [yes,e33,e53] using f)

theorem reduce {w : Region → Spot → ByteArray} (ok : verifyRest w = true) :
    AnalyticInput :=
  (accepted ok).complete.complete.analytic

theorem matching {w : Region → Spot → ByteArray} (ok : verifyRest w = true)
    (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    EMCStatement r k := (reduce ok).matching r k hr hk

theorem winners {w : Region → Spot → ByteArray} (ok : verifyRest w = true)
    (hk : 2 ≤ k) (hr : 1 ≤ r) {F : Family n} (u : ∀ X ∈ F, X.card = r) :
    (¬ F.HasHypergraphMatching k ∧ F.card = f n r k) ↔ Rigidity.Winners k r F :=
  Rigidity.characterization (reduce ok) hk hr u

end

#print axioms all33
#print axioms total
#print axioms accepted
#print axioms reduce
#print axioms matching
#print axioms winners
end Erdos1020.Pocket.Shorter
