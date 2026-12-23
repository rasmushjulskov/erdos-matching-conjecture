import Erdos1020General.PocketPrune

/-! Matching from a mixture of computed and directly proved domain exclusions. -/

namespace Erdos1020.Pocket

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

open Dyad Slice.Traces EMC EMC.Spec
noncomputable section

/-- A proof at any one retained domain. Its data need not be shared with another domain. -/
def Done (z : Region) (p : Spot) :=
  ∀ (m r : ℕ), 2 ≤ m → 3 ≤ r → Applies p m r →
    ∀ u : Setup ((m+1)*r-1) m r, ¬ Admissible u z

def Remaining := ∀ z, z ≠ Region.high → ∀ p ∈ needed z, Done z p

theorem done_of_bytes {p : Spot} {t : Table}
    (cfg : setup p.area z = some t) {b : ByteArray} (ok : (t.read p b).passes = true) :
    Done z p :=
  fun _ _ hm hr e _ h => reject_bytes hm hr h (input_law hm hr e) cfg ok

theorem done_of_numeric {p : Spot}
    (h : ∀ {m r}, 2 ≤ m → 3 ≤ r → Applies p m r → Numeric z (m+1) r) :
    Done z p := by
  intro m r hm hr e u t
  obtain ⟨_,f,⟨d⟩⟩ := h hm hr e
  exact f.formula.impossible d t

theorem from_full (h : Passed) : Remaining := by
  intro z hz p hp
  obtain ⟨t,cfg,ok⟩ := h z hz p.area
  obtain ⟨b,e⟩ := ok p (List.mem_filter.mpr ⟨(List.mem_filter.mp hp).1,by simp⟩)
  exact done_of_bytes cfg e

def check (w : Region → Spot → ByteArray) : Bool :=
  zones.all fun z => areas.all fun a =>
    match setup a z with
    | none => false
    | some t => (group z a).all fun p => !(keep z p) || (t.read p (w z p)).passes

theorem remaining {w : Region → Spot → ByteArray} (ok : check w = true) : Remaining := by
  intro z hz p hp
  have v : z ∈ zones := by cases z <;> first | contradiction | simp [zones]
  have u : p.area ∈ areas := by cases p.area <;> simp [areas]
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok z v) p.area u
  split at e
  · contradiction
  rename_i t cfg
  obtain ⟨mem,yes⟩ := List.mem_filter.mp hp
  have f := List.all_eq_true.mp e p (List.mem_filter.mpr ⟨mem,by simp⟩)
  exact done_of_bytes (b := w z p) cfg (by simpa [yes] using f)

namespace Remaining
variable (b : Remaining)
include b

theorem impossible (hm : 2 ≤ m) (hr : 3 ≤ r) {z : Region} (hz : z ≠ .high)
    {u : Setup ((m+1)*r-1) m r} (h : Admissible u z) : False := by
  by_cases s : z = .far ∧ m ≤ 6 ∧ r = 3
  · exact small_far hm s h
  obtain ⟨p,hp,e⟩ := covered hm hr s
  exact b z hz p hp m r hm hr e u h

theorem no_loss (hm : 2 ≤ m) (hr : 3 ≤ r) (s : Previous m r) :
    Excludes (m+1) r := by
  intro G H o
  obtain ⟨z,hz⟩ := (in_window hm hr rfl o s).some
  by_cases high : z = .high
  · subst z
    exact (Pencil.below_high (initial hm hr rfl) o.toOnLine s.rows).not_ge hz.2.2.1
  obtain ⟨u,h,_⟩ := realize hm hr rfl s o hz (Pencil.Calc.Caps.checked m hr z)
  exact b.impossible hm hr high h

theorem base (r : ℕ) (hr : 2 ≤ r) : LSStatement 3 r := by
  induction r,hr using Nat.le_induction with
  | base => exact ls_graph 3 (by decide)
  | succ r hr ih =>
    have u : 2 ≤ 3 := by decide
    have v : 2 ≤ r+1 := by omega
    have ex := b.no_loss le_rfl (show 3 ≤ r+1 by omega) (Previous.pair (by omega) ih)
    exact ((excludes_iff u v).mp ex).chord u v

theorem analytic : AnalyticInput := by
  intro k r hk hr smaller
  rcases hk.eq_or_lt with rfl | hi
  · exact b.no_loss le_rfl hr (Previous.pair hr (b.base _ (by omega)))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  exact b.no_loss (by omega) hr (Previous.major (by omega) smaller)

end Remaining

theorem erdos_1020 {w : Region → Spot → ByteArray} (ok : check w = true)
    (r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) : EMCStatement r k :=
  (remaining ok).analytic.matching r k hr hk

end

#print axioms done_of_bytes
#print axioms done_of_numeric
#print axioms from_full
#print axioms remaining
#print axioms Remaining.analytic
#print axioms erdos_1020
end Erdos1020.Pocket
