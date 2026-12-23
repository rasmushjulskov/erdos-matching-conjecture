import Erdos1020General.NodeFlow

/-! Average the income of one parent over its extensions. The mixed term is the exact response of the finite slice. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {p : Data} {b₀ : ℝ}

theorem Data.cubic (p : Data) (k : ℕ) {z : ℝ} (h : 0 ≤ z) :
    ∃ s : ℝ, ∀ c, p.H k z c =
      p.H k z 0+p.j*p.v*p.A k z+s*c+p.A k z*(c^2-p.j*p.v)-p.T k z*(c^3-p.κ*c^2) := by
  refine ⟨p.slopeH k z-p.κ*p.A k z+p.C*p.d*p.T k z,fun c => ?_⟩
  rw [Data.H,Data.H,p.chord_affine k h,p.chord_affine k h,← p.c_d,Data.κ]
  ring

theorem Data.line_shift (p : Data) (k : ℕ) (z c : ℝ) :
    p.line k z c = p.line k z 0+c*p.beta k z := by
  unfold Data.line
  ring

def pow (m r j : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  extend Y (fun X => jump m r G H X Y^j)

def blur (m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  extend Y (fun X => wobble m r G H X Y^2)

theorem response_split (G : Family n) (H : Row n → ℝ) (hy : 1 ≤ Yᶜ.card) :
    Low.response m r G H Y = pow m r 2 G H Y+
      extend Y (fun X => jump m r G H X Y*wobble m r G H X Y) := by
  unfold Low.response pow extend
  rw [← avg_add]
  apply avg_congr
  intro I _
  have t := slack_split m r G H hy (Y∪I)
  unfold Low.Z at t
  change _*(slack m r G H (Y∪I)-extend Y (slack m r G H)) = _
  rw [t]
  unfold jump
  ring

variable (q : Scene m r M T G H)
include q

theorem polynomial_mean (hy : Y ∈ space (r-1) (Fin n)) (k : ℕ) (pos : 0 ≤ Low.Z m r G H Y) :
    let z := Low.Z m r G H Y
    extend Y (fun X => p.H k z (jump m r G H X Y)+
      p.line k z (jump m r G H X Y)*wobble m r G H X Y-expense p k m r b₀*wobble m r G H X Y^2) =
    p.H k z 0+p.j*p.v*p.A k z+(p.A k z-p.beta k z)*(pow m r 2 G H Y-p.j*p.v)-
      p.T k z*(pow m r 3 G H Y-p.κ*pow m r 2 G H Y)+
      p.beta k z*(Low.response m r G H Y-p.j*p.v)-expense p k m r b₀*blur m r G H Y := by
  intro z
  have hc := card_pos.mpr (Clip.space_free q.f.within hy)
  obtain ⟨s,e⟩ := p.cubic k pos
  have j0 : extend Y (fun X => jump m r G H X Y) = 0 := Outer.jump_zero q.f.within hy _
  have w0 : extend Y (fun X => wobble m r G H X Y) = 0 := Outer.jump_zero q.f.within hy _
  have c0 := extend_constant (Y := Y) hc (p.H k z 0+p.j*p.v*p.A k z-p.A k z*(p.j*p.v))
  rw [response_split G H hc]
  have a (X : Row n) : p.H k z (jump m r G H X Y)+
      p.line k z (jump m r G H X Y)*wobble m r G H X Y-expense p k m r b₀*wobble m r G H X Y^2 =
      (p.H k z 0+p.j*p.v*p.A k z-p.A k z*(p.j*p.v))+s*jump m r G H X Y+
      (p.A k z+p.T k z*p.κ)*jump m r G H X Y^2-p.T k z*jump m r G H X Y^3+
      p.line k z 0*wobble m r G H X Y+p.beta k z*(jump m r G H X Y*wobble m r G H X Y)-
      expense p k m r b₀*wobble m r G H X Y^2 := by
    rw [e,p.line_shift k z]
    ring
  simp only [a]
  unfold pow blur
  unfold extend at j0 w0 c0 ⊢
  rw [avg_sub,avg_add,avg_add,avg_sub,avg_add,avg_add,c0,avg_mul_left,avg_mul_left,avg_mul_left,
    avg_mul_left,avg_mul_left,avg_mul_left,j0,w0]
  ring

def moments (p : Data) (k m r : ℕ) (G : Family n) (H : Row n → ℝ) (Y : Row n) :=
  let z := Low.Z m r G H Y
  (p.A k z-p.beta k z)*(pow m r 2 G H Y-p.j*p.v)-
    p.T k z*(pow m r 3 G H Y-p.κ*pow m r 2 G H Y)

theorem income_mean (a : Match p m r G H) (k : ℕ) (hy : Y ∈ space (r-1) (Fin n))
    (cap : ∀ X ∈ space r (Fin n), Y ∈ layer (r-1) X → |jump m r G H X Y| ≤ b₀) :
    let z := Low.Z m r G H Y
    H Y*(1-p.eta k+odds m r*moments p k m r G H Y+
      inclusion m r*p.beta k z*(diffScale m r*corr m r G H Y-energy m r G H)-
      odds m r*expense p k m r b₀*blur m r G H Y) ≤
      extend Y (fun X => earning p k m r G H X Y) := by
  intro z
  have hr := q.f.hr
  have hc := card_pos.mpr (Clip.space_free q.f.within hy)
  rcases (q.o.range Y).1.eq_or_lt with e|e
  · have t : (fun X => earning p k m r G H X Y) = fun _ => 0 := by
      funext X; simp [earning,← e]
    rw [t,extend_constant hc,← e,zero_mul]
  have pos := parent0 q hy e
  have h : extend Y (fun X => H Y*(odds m r*(p.H k z (jump m r G H X Y)+
      p.line k z (jump m r G H X Y)*wobble m r G H X Y-
        expense p k m r b₀*wobble m r G H X Y^2))) ≤
      extend Y (fun X => earning p k m r G H X Y) := by
    apply avg_mono
    intro I hi
    have t := Outer.on_extension (by omega) hy hi
    exact income_point q a k hy t.1 t.2 (cap _ t.1 t.2)
  apply le_trans _ h
  have v := polynomial_mean (p := p) (b₀ := b₀) q hy k pos
  dsimp only at v
  unfold extend at v ⊢
  rw [avg_mul_left,avg_mul_left,v]
  apply mul_le_mul_of_nonneg_left _ e.le
  have c := (p.valid k z pos).constant
  rw [a.tau] at c
  have s := response_id q.f G H hy
  have o := odds_id hr m
  have j : odds m r*(p.j*p.v) = inclusion m r*energy m r G H := by
    rw [a.j,a.v,← mul_assoc,o]
  unfold moments
  linear_combination c-p.beta k z*s+p.beta k z*j

#print axioms Data.cubic
#print axioms response_split
#print axioms polynomial_mean
#print axioms income_mean
end Erdos1020.Slice.Traces.Peak.Nodes
