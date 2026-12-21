import Erdos1020General.LayerAway

/-! Separate each output layer into its constant, linear and higher
components. This step also treats an input of rank one. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.TwoLayer
variable {n j t m r : ℕ} {f g h : Row n → ℝ} {a b : ℝ} {u : Fin n → ℝ}

theorem van_K (hr : r+j ≤ n) (p : Van univ r 2 f) : Van univ j 2 (K r univ f) :=
  p.applyK (by rw [card_univ,Fintype.card_fin]; omega)

theorem van_nested (hr : r ≤ j) (hn : j ≤ n) (p : Van univ r 2 f) :
    Van univ j 2 (nested r f) := by
  have v := van_K (by omega : r+(n-j) ≤ n) p
  have w := van_K (by omega : n-j+j ≤ n) v
  refine w.congr fun X hx => ?_
  have h := K_compl (s := (univ : Row n)) (k := j) (by simpa) r f hx
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem van_op (room : t+(j+1) ≤ n) (a : Van univ t 2 f)
    (v : Van univ (t-1) 2 g) (w : Van univ j 2 h) (m : ℕ) (b : ℝ) :
    Van univ (j+1) 2 (op m t j b f g h) := by
  intro B sub len
  unfold op away blend
  rw [add,scale,add,scale,scale,scale,van_K room a B sub len,
    van_K (by omega : t-1+(j+1) ≤ n) v B sub len,
    van_nested (Nat.le_succ j) (by omega : j+1 ≤ n) w B sub len]
  ring

theorem affine (hr : 1 ≤ r) (hn : r < n) (z : ∑ i, u i = 0)
    (v : Van univ r 2 g) (e : ∀ X ∈ space r (Fin n), f X-a-lin u X = g X) :
    mean r f = a ∧ norm r f = a^2+variance r u+norm r g := by
  have p := v.congr (g := fun X => f X-a-lin u X) (fun X hx => (e X hx).symm)
  have size : r < Fintype.card (Fin n) := by simpa
  have ne : (space r (Fin n)).Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_univ]; exact size.le)
  have eq := variance_eq hr hn z
  have d := dot_affine size.le z z p p
  have a0 := p.recover ne (avg_lin size.le z) eq.symm
  have c : ip r (lin u) (lin u) = variance r u := by rw [eq]; simp [ip,dot,mean,sq]
  have z0 : ip r (fun X => f X-a-lin u X) (fun X => f X-a-lin u X) = norm r g :=
    avg_congr fun X hx => congrArg (fun y => y*y) (e X hx)
  rw [c,z0] at d
  exact ⟨a0.1,by rw [d,norm]; ring⟩

theorem input (hr : 1 ≤ r) (hn : r < n) (f : Row n → ℝ) :
    norm r f = mean r f ^ 2 + variance r (coeff r f) + norm r (rest r f) :=
  (affine hr hn (sum_coeff _ _) (van_rest hr (by simpa) f)
    (fun _ _ => rfl)).2

theorem K_affine (room : r+j ≤ n) (f : Row n → ℝ)
    {X : Row n} (hx : X ∈ space j (Fin n)) :
    K r univ (rest r f) X = K r univ f X-mean r f-
      (-(r:ℝ)/(n-j:ℕ)*lin (coeff r f) X) := by
  have c : (univ \ X).card = n-j := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,(mem_powersetCard.mp hx).2]
  have d : r ≤ (univ \ X).card := by omega
  have e : lin (coeff r f) (univ \ X) = -lin (coeff r f) X := by
    rw [lin,sum_outside,sum_coeff,zero_sub]; rfl
  unfold K rest linPart
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr d),restricted_lin _ d,c,e]
  ring

theorem nested_affine (h : Row n → ℝ) {X : Row n} (hx : X ∈ space (j+1) (Fin n)) :
    nested j (rest j h) X = nested j h X - mean j h -
      (j:ℝ)/(j+1:ℕ)*lin (coeff j h) X := by
  have c := (mem_powersetCard.mp hx).2
  have d : j ≤ X.card := by omega
  unfold nested rest linPart
  rw [avg_sub,avg_sub,avg_const (powersetCard_nonempty.mpr d),restricted_lin _ d,c]

def constant (m t j : ℕ) (b : ℝ) (f g h : Row n → ℝ) :=
  (m:ℝ)*mean2 t b f g + damp m*mean j h

theorem op_affine (room : t+(j+1) ≤ n) (m : ℕ) (b : ℝ) (f g h : Row n → ℝ)
    {X : Row n} (hx : X ∈ space (j+1) (Fin n)) :
    op m t j b f g h X - constant m t j b f g h -
      lin (co m t j b (coeff t f) (coeff (t-1) g) (coeff j h)) X =
      op m t j b (rest t f) (rest (t-1) g) (rest j h) X := by
  unfold op away constant mean2
  rw [co_lin,K_affine room f hx,K_affine (by omega : t-1+(j+1) ≤ n) g hx,nested_affine h hx]
  unfold spin blend
  ring

#print axioms affine
#print axioms van_op
#print axioms op_affine
end Erdos1020.Slice.TwoLayer
