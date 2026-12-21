import Erdos1020General.MarkSharp
import Erdos1020General.MarkJump

/-! Both exterior link inequalities. We use a single lower bound for
the failure at the last mark after omission of the named point. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m s t : ℕ} {M T : Row n} {i j : Fin n} {G : Family n} {H f : Row n → ℝ}
  {a b z u v w y : ℝ}

def siteCharge (m t : ℕ) (u v : ℝ) :=
  price (m+1) t*u+v

def siteGain (m t : ℕ) (G : Family n) (H : Row n → ℝ) (T : Row n) (i : Fin n) :=
  (1-lowerFail (m+1) t)*link (t+1) (ind G) T i+lowerFail (m+1) t*link t H T i

def sharpBill (m t : ℕ) (u v e h : ℝ) :=
  siteCharge m t (lineCost m (failure (m+1) t) (newUpper m t) u e)
    (lineCost m (lowerFail (m+1) t) (newLower m t) v h)

def coarseBill (m t : ℕ) (u v : ℝ) :=
  siteCharge m t ((1-failure (m+1) t)*u) ((1-lowerFail (m+1) t)*v)

theorem Frame.site_sharp (p : Frame m (t+1) M T) (o : Pair (m+1) (t+1) G H)
    (l : Last M j) (ls : LSStatement (m+1) t) (hi : i ∈ T) :
    siteGain m t G H T i ≤ sharpBill m t
      (single (t+1) M (ind G) (T.erase i)) (single t M H (T.erase i))
      (lastCost (t+1) j (ind G) (T.erase i)) (lastCost t j H (T.erase i)) := by
  have h := p.hr
  have ht : 2 ≤ t := by omega
  have a := p.hm
  have k : 2 ≤ m+1 := by omega
  have r : 2 ≤ M.card := by rwa [p.size]
  have z : (T.erase i).card = (m+1)*t-1 := by rw [card_erase_of_mem hi,p.pop,Nat.add_sub_cancel]
  have u := l.sharp_mean (decreasing_ind o.shifted) (decreasing_ind o.shifted)
    (ind_range G) (fun _ => le_rfl) r
    (by rw [p.size,z,Nat.add_sub_cancel]; exact step_room a ht : M.card+(t+1-1) ≤ (T.erase i).card)
    p.order hi
  have v := l.sharp_mean o.dec (dec_support o.dec) o.range o.dom r
    (by rw [p.size,z]; have := step_room a ht; omega : M.card+(t-1) ≤ (T.erase i).card) p.order hi
  have e : endpoint ((m+1)*t-1) t m = failure (m+1) t := rfl
  have f : endpoint ((m+1)*t-1) (t-1) m = lowerFail (m+1) t := endpoint_lower k ht
  dsimp only at u v
  have g := p.select_at o ls hi
  rw [Nat.add_sub_cancel,z,p.size,e,← newUpper] at u
  rw [z,p.size,f,← newLower] at v
  rw [Nat.add_sub_cancel,z] at g
  unfold siteGain sharpBill siteCharge
  linarith only [unprice k ht g,v,mul_le_mul_of_nonneg_left u (price_pos k ht).le,
    price_eq k ht,congrArg (· * link (t+1) (ind G) T i) (price_eq k ht)]

theorem line_increase (hm : 2 ≤ m) (z1 : z ≤ 1) (loss : 0 ≤ 1-b-m*(z-b))
    (h : u ≤ v) (d : y ≤ w) :
    lineCost m b z u w ≤ lineCost m b z v y := by
  have p := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sub_nonneg.mpr z1)
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  unfold lineCost
  refine div_le_div_of_nonneg_right ?_ g.le
  linarith only [mul_le_mul_of_nonneg_left h p,mul_le_mul_of_nonneg_left d loss]

theorem line_coarse (hm : 2 ≤ m) (loss : 0 ≤ 1-b-m*(z-b)) (h : u ≤ w) :
    lineCost m b z u w ≤ (1-b)*u := by
  have g : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < m by omega))
  rw [lineCost,div_le_iff₀ g]
  linarith only [mul_le_mul_of_nonneg_left h loss]

theorem bill_inc (hm : 2 ≤ m) (ht : 2 ≤ t) {u' v' w' y' : ℝ}
    (hu : u ≤ u') (hv : v ≤ v') (hw : w' ≤ w) (hy : y' ≤ y) :
    sharpBill m t u v w y ≤ sharpBill m t u' v' w' y' :=
  add_le_add (mul_le_mul_of_nonneg_left
    (line_increase hm (endpoint_le _ _ _) (new_steps hm ht).1 hu hw)
    (price_pos (by omega) ht).le) (line_increase hm (endpoint_le _ _ _) (new_steps hm ht).2 hv hy)

theorem bill_coarse (hm : 2 ≤ m) (ht : 2 ≤ t) (hu : u ≤ w) (hv : v ≤ y) :
    sharpBill m t u v w y ≤ coarseBill m t u v :=
  add_le_add (mul_le_mul_of_nonneg_left (line_coarse hm (new_steps hm ht).1 hu)
    (price_pos (by omega) ht).le) (line_coarse hm (new_steps hm ht).2 hv)

#print axioms Frame.site_sharp
#print axioms bill_inc
#print axioms bill_coarse
end Erdos1020.Slice.Traces
