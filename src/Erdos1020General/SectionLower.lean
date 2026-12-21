import Erdos1020General.SectionBase

/-! A lower bound for the mixed moment of deletion and slack using
the full last link. We keep the disjoint correlation in the answer. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Ordered.Sections
variable {n k r : ℕ} {a : Fin n} {Y : Row n} {G : Family n} {H : Row n → ℝ}

def factor (k r : ℕ) := 1 + (1/(k:ℝ)) * R r
def kept (k r : ℕ) := factor k r - 1/(k:ℝ)/lowWeight k r

theorem share (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) :
    factor k r * (((r-1:ℕ):ℝ)/n) = 1/(k:ℝ) * R r := by
  have nt : (n:ℝ) = (k:ℝ)*r + ((r-1:ℕ):ℝ) := by
    exact_mod_cast (by rw [pop,Nat.succ_mul]; omega : n = k*r+(r-1))
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have rp : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  rw [nt,factor,R]
  field_simp

theorem split_avg (a : Fin n) (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (f : Row n → ℝ) :
    factor k r * mean (r-1) f = offMean r a f + 1/(k:ℝ)*R r * lastMean r a f := by
  have e := avg_insert (ground a) a (notMem_erase _ _) (r-1) (by omega) f
  have size : ((ground a).card:ℝ)+1 = n := by
    have := (off_size hk hr pop).2.1
    exact_mod_cast (by rw [ground, card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin]; omega : (ground a).card+1 = n)
  rw [size,show insert a (ground a) = univ from insert_erase (mem_univ _)] at e
  rw [mean,space,e,mul_add,← mul_assoc,share hk hr pop,← mul_assoc]
  have v : factor k r * (1 - ((r-1:ℕ):ℝ) / n) = 1 := by
    rw [mul_sub,mul_one,share hk hr pop,factor]; ring
  rw [v,one_mul,add_comm]
  rfl

theorem mixed (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1)
    (G : Family n) (H : Row n → ℝ) :
    den n k r * ip r (nested (r-1) H) (slack k r G H) =
      mean (r-1) (fun Y => H Y * value k r G H Y) := by
  have hn := (off_size hk hr pop).2.2
  have e : den n k r * ip r (nested (r-1) H) (slack k r G H) =
      ip r (nested (r-1) H) (value k r G H) := by
    unfold ip dot
    rw [← avg_mul_left]
    exact avg_congr fun X _ => by rw [mul_left_comm,value_eq hk hr pop]
  rw [e,adj_extend (by omega) (by omega)]
  refine avg_congr fun Y hy => ?_
  have card := (mem_powersetCard.mp hy).2
  dsimp only
  rw [extension (by rw [card_compl,Fintype.card_fin,card]; omega : 1+r ≤ Yᶜ.card)]

theorem full_lower (hk : 2 ≤ k) (hr : 2 ≤ r) (pop : n = (k+1)*r-1) (ha : Final a)
    (ls : LSStatement k r) (p : Pair (k+1) r G H) :
    1/(k:ℝ) * (upWeight k r * (offMean r a H + kept k r * lastMean r a H) -
      (1-lowWeight k r * R r) * c00 r a H -
      (lowWeight k r * R r + kept k r) * c01 r a H) ≤
    factor k r * (den n k r * ip r (nested (r-1) H) (slack k r G H)) := by
  have le : 1/(k:ℝ) ≤ lowWeight k r := point_share hk hr
  have kp : 0 ≤ kept k r := by
    have pr : 0 ≤ 1/(k:ℝ) * R r := by unfold R; positivity
    unfold kept factor
    linarith only [pr,(div_le_one (low_pos hk hr)).mpr le]
  have last := mul_le_mul_of_nonneg_left (last_pay a hk hr pop ls p) kp
  have h := off_pay hk hr pop ha ls p
  rw [mixed hk hr pop,split_avg a hk hr pop]
  simp only [offMean,lastMean,c00,c01,dot,part,kept,factor] at last h ⊢
  unfold part at last ⊢
  linarith only [last,h]

#print axioms split_avg
#print axioms mixed
#print axioms full_lower
end Erdos1020.Slice.Ordered.Sections
