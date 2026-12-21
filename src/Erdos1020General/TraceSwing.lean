import Erdos1020General.TraceAway
import Erdos1020General.OppositePair

/-! Apply the centred two-layer estimate on the actual exterior set. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m q t : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}
  {e : Fin q ↪ Fin n}

def density (m t : ℕ) (T : Row n) (G : Family n) (H : Row n → ℝ) :=
  Score m t (avg (layer (t+1) T) (ind G)) (avg (layer t T) H)

def budget (m t d : ℕ) (M T : Row n) (G : Family n) (H : Row n → ℝ) :=
  Score m t (avg (layer t T) (fun X => refusal m t M G X ^ d))
    (avg (layer (t-1) T) (fun X => refusal m t M (Positives H) X ^ d))

theorem Frame.density_pos (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (hit : ∃ X ∈ G, X ⊆ T) : 0 < density m t T G H := by
  have hr := p.hr
  have hm := p.hm
  have h := p.mass_pos o hit
  have u : mass m (t+1) G H T ≤ avg (layer (t+1) T) (ind G) :=
    avg_mono fun X hx => (p.gain_range o hx).2
  exact add_pos_of_pos_of_nonneg (mul_pos (up_pos (by omega) (by omega)) (h.trans_le u))
    (mul_nonneg (low_pos (by omega) (by omega)).le (avg_range fun Y _ => o.range Y).1)

theorem pull_density (im : univ.map e = T) (m t : ℕ) (G : Family n) (H : Row n → ℝ) :
    TwoLayer.mean2 (t+1) (lowWeight m t) (pull e (ind G)) (pull e H) = density m t T G H := by
  rw [TwoLayer.mean2,mean_pull im,mean_pull im,Nat.add_sub_cancel]
  rfl

theorem pull_budget (im : univ.map e = T) (m t : ℕ) (M : Row n) (G : Family n) (H : Row n → ℝ) :
    let f := pull e (refusal m t M G)
    let g := pull e (refusal m t M (Positives H))
    TwoLayer.mean2 t (lowWeight m t) f g = budget m t 1 M T G H ∧
      TwoLayer.size2 t (lowWeight m t) f g = budget m t 2 M T G H := by
  dsimp only
  constructor
  · simp only [TwoLayer.mean2,mean_pull im,budget,pow_one]
    rfl
  have norm (j : ℕ) (f : Row n → ℝ) :
      TwoLayer.norm j (pull e f) = avg (layer j T) (fun X => f X^2) := by
    rw [← mean_pull im]
    simp only [TwoLayer.norm,mean,ip,EMC.Spec.dot,pull,sq]
    rfl
  rw [TwoLayer.size2,norm,norm]
  rfl

theorem pull_test (im : univ.map e = T) (m t j : ℕ) (M : Row n)
    (G : Family n) (H : Row n → ℝ) (L : Family n) (X : Row q)
    (test : lowWeight m t ≤ testOff m t M T G H (X.map e)) :
    m*lowWeight m t ≤ TwoLayer.op m t j (lowWeight m t) (pull e (refusal m t M G))
      (pull e (refusal m t M (Positives H))) (pull e (refusal m t M L)) X := by
  rw [TwoLayer.op,TwoLayer.away,K_pull im,K_pull im]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left test (Nat.cast_nonneg _))
    (mul_nonneg (TwoLayer.damp_pos m).le ?_)
  exact div_nonneg (sum_nonneg fun _ _ => refusal_nn _ _ _ _ _) (Nat.cast_nonneg _)

theorem Frame.swing (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (ls : LSStatement m t) (hit : ∃ X ∈ G, X ⊆ T) :
    TwoLayer.Swing m (lowWeight m t) (density m t T G H)
      (budget m t 1 M T G H) (budget m t 2 M T G H) := by
  have hr := p.hr
  have hm := p.hm
  have v : 2 ≤ m := by omega
  have u : 2 ≤ t := by omega
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  have s : TwoLayer.Size m t T.card := ⟨hm,u,p.pop⟩
  have b : lowWeight m t ≤ 1 := by
    have := up_nonneg v u
    unfold upWeight at this
    linarith
  have pos := p.density_pos o hit
  obtain ⟨x,y⟩ := pull_budget im m t M G H
  rw [← pull_density im] at pos ⊢
  rw [← x,← y]
  have two : m = 2 → lowWeight m t = 1/2 := by
    rintro rfl
    exact Weights.two_eq u
  refine s.test (Weights.third v u) b two _ _ (fun X _ => ind_range _ _) (fun X _ => o.range _)
    pos ?_ ?_
  · intro X hx selected
    have ok : X.map e ∈ G := by
      by_contra miss
      simp [pull,ind,miss] at selected
    exact pull_test im m t t M G H G X (p.off_top o ls (image_row im hx) ok)
  intro X hx selected
  exact pull_test im m t (t-1) M G H (Positives H) X (p.off_bottom o ls (image_row im hx) selected)

#print axioms Frame.density_pos
#print axioms Frame.swing
end Erdos1020.Slice.Traces
