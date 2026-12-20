import Erdos1020General.CertAtlas
import Erdos1020General.ChordConclusion

/-! The seven closed moment regions. The low region on the corner
uses an improved lower bound on v, stated explicitly. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice

open Domains

structure Coordinates where
  e : ℝ
  eStar : ℝ
  v : ℝ
  vStar : ℝ
  pi : ℝ

def ext (n k : ℕ) : Row n := univ.filter (fun i => k-1 ≤ i.val)

def exteriorAverage (k r : ℕ) (G : Family n) (H : Row n → ℝ) :=
  Score (k-1) (r-1) (avg (layer r (ext n k)) (ind G))
    (avg (layer (r-1) (ext n k)) H)

def coordinates (k r : ℕ) (G : Family n) (H : Row n → ℝ) : Coordinates :=
  let x := 1/((k-1 : ℕ):ℝ)
  let y := 1/(r:ℝ)
  let b := lowWeight k r
  let B := lowWeight (k-1) r
  let E := 1 - target k r
  let D := failure k r
  let a := 1 + x*(1-y)
  let s := (a-x)/(a*(a-x*y))
  let tau := y/((1+x)*(1-y))
  let c := (a-x*y)/(a-x)*(D+B*y*E-B*y*E*a)/b
  { e := mean r (ind G) - mean (r-1) H
    eStar := y * E
    v := variance r (label (k-1) r G H)
    vStar := s * c^2 * (1+tau)
    pi := exteriorAverage k r G H }

def floorV (k r : ℕ) : ℝ := if 25 ≤ k ∧ 24 ≤ r then 1/16 else 1/1000

structure Window (k r : ℕ) (p : Coordinates) : Prop where
  edge : p.eStar ≤ p.e
  cap : p.e ≤ 61/100
  lower : floorV k r ≤ p.v
  upper : p.v ≤ 9/4
  small : 3/100 ≤ p.pi
  large : p.pi ≤ 1

def Near (p : Coordinates) :=
  p.eStar ≤ p.e ∧ p.e ≤ p.eStar+1/10 ∧ 17/20*p.vStar ≤ p.v ∧ p.v ≤ 11/10*p.vStar

def InRegion (k r : ℕ) (p : Coordinates) : Region → Prop
  | .low => p.eStar ≤ p.e ∧ p.e ≤ p.eStar+1/10 ∧ floorV k r ≤ p.v ∧ p.v ≤ 17/20*p.vStar
  | .high => p.eStar ≤ p.e ∧ p.e ≤ p.eStar+1/10 ∧ 11/10*p.vStar ≤ p.v ∧ p.v ≤ 9/4
  | .middle => p.eStar+1/10 ≤ p.e ∧ p.e ≤ p.eStar+3/10 ∧ 1/1000 ≤ p.v ∧ p.v ≤ 9/4
  | .far => p.eStar+3/10 ≤ p.e ∧ p.e ≤ 61/100 ∧ 1/1000 ≤ p.v ∧ p.v ≤ 9/4
  | .small => Near p ∧ 3/100 ≤ p.pi ∧ p.pi ≤ 7/50
  | .medium => Near p ∧ 7/50 ≤ p.pi ∧ p.pi ≤ 13/50
  | .large => Near p ∧ 13/50 ≤ p.pi ∧ p.pi ≤ 1

theorem Window.some {k r : ℕ} {p : Coordinates} (h : Window k r p) :
    ∃ z, InRegion k r p z := by
  have v0 : 1/1000 ≤ p.v := le_trans (by unfold floorV; split <;> norm_num) h.lower
  rcases le_total (p.eStar+1/10) p.e with hi | lo
  · rcases le_total (p.eStar+3/10) p.e with a | b
    · exact ⟨.far,a,h.cap,v0,h.upper⟩
    exact ⟨.middle,hi,b,v0,h.upper⟩
  rcases le_total p.v (17/20*p.vStar) with a | b
  · exact ⟨.low,h.edge,lo,h.lower,a⟩
  rcases le_total (11/10*p.vStar) p.v with u | v
  · exact ⟨.high,h.edge,lo,u,h.upper⟩
  have near : Near p := ⟨h.edge,lo,b,v⟩
  rcases le_total p.pi (7/50) with s | m
  · exact ⟨.small,near,h.small,s⟩
  rcases le_total p.pi (13/50) with l | t
  · exact ⟨.medium,near,m,l⟩
  exact ⟨.large,near,t,h.large⟩

def BoundsInput : Prop :=
  ∀ k r : ℕ, 4 ≤ k → 3 ≤ r → Smaller k r →
    ∀ (G : Family (k*r-1)) (H : Row (k*r-1) → ℝ), Obstruction k r G H →
      Window k r (coordinates k r G H)

def RegionFree (z : Region) (k r : ℕ) : Prop :=
  4 ≤ k → 3 ≤ r → Smaller k r →
    ∀ (G : Family (k*r-1)) (H : Row (k*r-1) → ℝ), Obstruction k r G H →
      ¬ InRegion k r (coordinates k r G H) z

def PieceInputs : Prop := ∀ z, Claims (RegionFree z) (plan z)

theorem covered (bounds : BoundsInput) (checked : PieceInputs) (k r : ℕ)
    (hk : 4 ≤ k) (hr : 3 ≤ r) (s : Smaller k r) : Excludes k r := by
  intro G H h
  obtain ⟨z,hz⟩ := (bounds k r hk hr s G H h).some
  exact Domains.complete (P := RegionFree) checked z k r hk hr hk hr s G H h hz

theorem by_pieces (three : ThreeExclusion) (pat : ThreePatterns.AtThree)
    (bounds : BoundsInput) (checked : PieceInputs) : AnalyticInput :=
  from_patterns three pat (covered bounds checked)

#print axioms Window.some
#print axioms covered
#print axioms by_pieces
end Erdos1020.Slice
