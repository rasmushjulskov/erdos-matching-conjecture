import Erdos1020General.PencilAverage

/-! The spectral observations for any two upper functions. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def spectra (r : ℕ) (f g : Row n → ℝ) : Spectra where
  I := ⟨linearGram r f f, linearGram r f g, linearGram r g g⟩
  N := ⟨ip r (D r f) f, ip r (D r f) g, ip r (D r g) g⟩
  S := ⟨ip r (D r f) (D r f), ip r (D r f) (D r g), ip r (D r g) (D r g)⟩

def covar (r : ℕ) (f g : Row n → ℝ) : Sym := ⟨cov r f f,cov r f g,cov r g g⟩

theorem swap (r : ℕ) (f g : Row n → ℝ) : ip r f g = ip r g f := comm _ _ _

theorem flip (r : ℕ) (f g : Row n → ℝ) : cov r f g = cov r g f := by
  rw [cov,cov,swap,mul_comm]

theorem gram_flip (r : ℕ) (f g : Row n → ℝ) :
    linearGram r f g = linearGram r g f := swap _ _ _

theorem two_by_two (q : Fin 2 → Fin 2 → ℝ) (x y : ℝ) :
    form ![x,y] ![x,y] q = x*(x*q 0 0 + y*q 0 1) + y*(x*q 1 0 + y*q 1 1) := by
  simp [form,Fin.sum_univ_two]

theorem pair_band (hr : 3 ≤ r) (hn : 2*r ≤ n) (f g : Row n → ℝ)
    (C : Sym) (h : ∀ x y, (covar r f g).quad x y ≤ C.quad x y) :
    (spectra r f g).Banded (lo r (n-r)) (hi r (n-r)) C := by
  intro x y
  let F : Fin 2 → Row n → ℝ := ![f,g]
  let a : Fin 2 → ℝ := ![x,y]
  have b := (matrix_band hr (show 2*r ≤ Fintype.card (Fin n) by simpa) F).1 a
  have e : form a a (R r F) = (covar r f g).quad x y - (spectra r f g).I.quad x y := by
    rw [two_by_two]
    simp [F,Slice.R,covar,spectra,Sym.quad,flip r g f,gram_flip r g f]
    ring
  have u : form a a (W r F) = (spectra r f g).N.quad x y - (spectra r f g).I.quad x y := by
    rw [two_by_two]
    simp [F,Slice.W,spectra,Sym.quad,D_symmetric (show 2 ≤ r by omega)
      (show r < n by omega) g f,gram_flip r g f]
    ring
  have v : form a a (Z r F) = (spectra r f g).S.quad x y - (spectra r f g).I.quad x y := by
    rw [two_by_two]
    simp [F,Slice.Z,spectra,Sym.quad,swap r (D r g) (D r f),gram_flip r g f]
    ring
  rw [Fintype.card_fin,e,u,v] at b
  exact b.inflate (lo_nonneg _ _) (hi_nonneg _ _) (by linarith only [h x y])

theorem cov_mix (r : ℕ) (f g : Row n → ℝ) (a b c d : ℝ) :
    cov r (fun X => a*f X+b*g X) (fun X => c*f X+d*g X) =
      a*c*cov r f f+(a*d+b*c)*cov r f g+b*d*cov r g g := by
  have e : avg (space r (Fin n)) (fun X => g X * f X) =
      avg (space r (Fin n)) (fun X => f X * g X) := swap _ _ _
  unfold cov ip dot mean
  simp only [add_mul,mul_add,mul_assoc,avg_add,avg_mul_left]
  simp only [← mul_assoc, mul_comm (f _) d,mul_comm (g _) d,mul_comm (f _) c,mul_comm (g _) c]
  simp only [mul_assoc,avg_mul_left,e]
  ring

#print axioms pair_band
#print axioms cov_mix
end Erdos1020.Slice.Traces.Pencil
