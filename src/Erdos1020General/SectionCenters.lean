import Erdos1020General.SectionChain

/-! Means of the upper and lower sections. The mass shifted to the last
link costs nothing extra in the mean of the corrected test. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def edgeOff (r : ℕ) (a : Fin n) (G : Family n) :=
  avg (layer r (ground a)) (ind G)
def edgeOn (r : ℕ) (a : Fin n) (G : Family n) :=
  avg (layer (r-1) (ground a)) (part a (ind G))

theorem off_room (a : Fin n) (h : 2*r ≤ n) : r ≤ (ground a).card := by
  rw [ground,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega

theorem upper_mean (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n) (G : Family n) :
    edgeOff r a G = mean r (ind G) + rate n r * (mean r (ind G) - edgeOn r a G) := by
  have e := avg_insert (ground a) a (notMem_erase _ _) r hr (ind G)
  have size : ((ground a).card:ℝ)+1 = n := by
    exact_mod_cast (by rw [ground, card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]; omega : (ground a).card+1 = n)
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have large : (r:ℝ) < n := by exact_mod_cast (by omega : r < n)
  have nn := sub_pos.mpr large
  rw [size,show insert a (ground a) = univ from insert_erase (mem_univ _)] at e
  rw [mean,space,e,rate,Nat.cast_sub (by omega : r ≤ n),edgeOff,edgeOn]
  unfold part
  field_simp
  ring

theorem upper_chain (ha : Final a) (hr : 1 ≤ r) (room : 2*r ≤ n)
    (sh : IsLeftShifted G) :
    edgeOn r a G ≤ mean r (ind G) ∧ mean r (ind G) ≤ edgeOff r a G := by
  have le : edgeOn r a G ≤ edgeOff r a G := by
    unfold edgeOn
    rw [← avg_inc_marginal (off_room a room) (Nat.sub_le _ 1)]
    refine avg_mono fun X hx => ?_
    have sz := (mem_powersetCard.mp hx).2
    have ne : (layer (r-1) X).Nonempty := powersetCard_nonempty.mpr (by omega)
    rw [← avg_const ne (ind G X)]
    exact avg_mono fun Y hy => moved ha r sh hx hr hy
  have h := upper_mean a hr room G
  have pos : 0 ≤ rate n r := by unfold rate; positivity
  have e : edgeOn r a G ≤ mean r (ind G) := by
    by_contra! hlt
    linarith only [le,h,hlt,mul_nonpos_of_nonneg_of_nonpos pos (sub_nonpos.mpr hlt.le)]
  exact ⟨e,by linarith only [h,mul_nonneg pos (sub_nonneg.mpr e)]⟩

theorem mean_lift (a : Fin n) (room : 2*r ≤ n) (H : Row n → ℝ) :
    avg (layer (r-1) (ground a)) (liftPart r a H) = lastMean r a H :=
  avg_inc_marginal ((Nat.sub_le _ _).trans (off_room a room)) (Nat.sub_le _ 1) _

theorem corrected_mean (a : Fin n) (hr : 1 ≤ r) (room : 2*r ≤ n)
    (k : ℕ) (G : Family n) (H : Row n → ℝ) :
    avg (layer r (ground a)) (corrected k r a G H) =
      offMean r a H + upWeight k r * (1+rate n r) * (mean r (ind G)-offMean r a H) := by
  have e := upper_mean a hr room G
  unfold edgeOff edgeOn at e
  unfold corrected upperTest blend nested delta offMean
  rw [avg_add,avg_add,avg_mul_left,avg_mul_left,avg_mul_left,
    avg_inc_marginal (off_room a room) (Nat.sub_le _ _),
    avg_inc_marginal (off_room a room) (Nat.sub_le _ _),avg_sub,e,upWeight]
  ring

#print axioms upper_mean
#print axioms upper_chain
#print axioms corrected_mean
end Erdos1020.Slice.Ordered.Sections
