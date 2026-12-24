import Erdos1020General.ClipOne

/-! The conditional mean and variance of the centred label added to a lower row. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Clip

variable {ι : Type*} {S : Finset ι} {q h x z v : ℝ} {n r : ℕ} {a : Fin n → ℝ}

def B (n r : ℕ) : ℝ := ((n-(r-1):ℕ):ℝ)
def ell (n r : ℕ) : ℝ := n / B n r
def shift (r : ℕ) (a : Fin n → ℝ) (Y : Row n) (i : Fin n) :=
  a i + lin a Y / B n r

def mass (r : ℕ) (a : Fin n → ℝ) : ℝ := (r:ℝ) / n * ∑ i, (a i)^2

variable {Y : Row n}

theorem bpos (hn : r < n) : 0 < B n r := by
  unfold B; exact_mod_cast (show 0 < n-(r-1) by omega)

theorem tpos (hr : 2 ≤ r) : 0 < ((r-1:ℕ):ℝ) := by
  exact_mod_cast (show 0 < r-1 by omega)

theorem ell_eq (hr : 2 ≤ r) (hn : r < n) :
    ell n r = 1 + ((r-1:ℕ):ℝ) / B n r := by
  have p := bpos hn
  have e : B n r + ((r-1:ℕ):ℝ) = n := by unfold B; exact_mod_cast (show n-(r-1)+(r-1)=n by omega)
  unfold ell
  field_simp
  linarith

theorem size (hy : Y ∈ space (r-1) (Fin n)) :
    (Yᶜ.card:ℝ) = B n r := by
  rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hy).2]; rfl

theorem space_free (hn : r < n) (hy : Y ∈ space (r-1) (Fin n)) :
    Yᶜ.Nonempty := by
  rw [← card_pos,card_compl,Fintype.card_fin,(mem_powersetCard.mp hy).2]
  omega

theorem singleton_mean (Y : Row n) (f : Row n → ℝ) :
    extend Y f = avg Yᶜ (fun i => f (insert i Y)) := by
  simp [extend,layer,powersetCard_one,avg,sum_map,union_singleton]

theorem outside (hy : Y ∈ space (r-1) (Fin n)) (f : Fin n → ℝ) :
    avg Yᶜ f = ((∑ i, f i) - ∑ i ∈ Y, f i) / B n r := by
  have e : Yᶜ = univ \ Y := by ext; simp
  rw [avg,size hy,e,sum_outside]

theorem shift_avg (hn : r < n) (ha : ∑ i, a i = 0) (hy : Y ∈ space (r-1) (Fin n)) :
    avg Yᶜ (shift r a Y) = 0 := by
  unfold shift
  rw [avg_add,avg_const (space_free hn hy),outside hy,ha,lin]
  ring

theorem shift_le (hr : 2 ≤ r) (hn : r < n) (h : ∀ i, a i ≤ q)
    (hy : Y ∈ space (r-1) (Fin n)) (i : Fin n) :
    shift r a Y i ≤ ell n r * q := by
  have s : lin a Y ≤ ((r-1:ℕ):ℝ) * q := by
    refine le_trans (sum_le_sum (fun j (_ : j ∈ Y) => h j)) ?_
    rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp hy).2]
  rw [ell_eq hr hn,add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add (h i) (div_le_div_of_nonneg_right s (by unfold B; positivity))

theorem cauchy (hy : Y ∈ space (r-1) (Fin n)) (hr : 2 ≤ r) (a : Fin n → ℝ) :
    (lin a Y)^2 / ((r-1:ℕ):ℝ) ≤ ∑ j ∈ Y, (a j)^2 := by
  have s := (mem_powersetCard.mp hy).2
  have e := square (show Y.Nonempty by rw [← card_pos,s]; omega) a
  unfold avg at e
  rw [s] at e
  have p := tpos hr
  unfold lin
  field_simp at e ⊢
  linarith

theorem shift_var (hr : 2 ≤ r) (hn : r < n) (ha : ∑ i, a i = 0)
    (hy : Y ∈ space (r-1) (Fin n)) :
    (r:ℝ) / ell n r * avg Yᶜ (fun i => (shift r a Y i)^2) ≤
      mass r a - r / (((r-1:ℕ):ℝ)*B n r) * lin a Y^2 := by
  have g : avg Yᶜ (fun i => (shift r a Y i)^2) =
      avg Yᶜ (fun i => (a i)^2) - (lin a Y/B n r)^2 := by
    have e : (fun i => (shift r a Y i)^2) =
        (fun i => (a i)^2 + (2*(lin a Y/B n r))*a i + (lin a Y/B n r)^2) := by
      funext i; unfold shift; ring
    rw [e,avg_add,avg_add,avg_mul_left,avg_const (space_free hn hy),outside hy a,ha,lin]
    ring
  have b := bpos hn
  have t := tpos hr
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have e : B n r + ((r-1:ℕ):ℝ) = n := by unfold B; exact_mod_cast (show n-(r-1)+(r-1)=n by omega)
  rw [g,outside hy,mass,ell]
  have c := mul_le_mul_of_nonneg_left (cauchy hy hr a) (show (0:ℝ) ≤ r / (n:ℝ) by positivity)
  field_simp at c ⊢
  linear_combination B n r * c - (lin a Y)^2 * e

#print axioms ell_eq
#print axioms shift_avg
#print axioms shift_le
#print axioms cauchy
#print axioms shift_var
end Erdos1020.Slice.Clip
