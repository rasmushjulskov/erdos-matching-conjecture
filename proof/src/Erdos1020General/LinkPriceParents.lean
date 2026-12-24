import Erdos1020General.LinkPriceRates
import Erdos1020General.RankLink
import Erdos1020General.PeakPrice

/-! Conditional means through a label and the shifted insertion cap.
Only a positive parent is used to pay the price. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice
open Ordered Ordered.Sections
variable {n m r : ℕ} {a : Fin n} {G : Family n} {H : Row n → ℝ}
open Traces Traces.Peak
variable {M T : Row n}
variable {X Y S : Row n} {i : Fin n} {q C B : ℝ} {t : ℕ}

abbrev parents (r : ℕ) (a : Fin n) := layer (r-1-1) (ground a)
abbrev children (r : ℕ) (a : Fin n) := layer (r-1) (ground a)

def zed (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) :=
  part a (slack m r G H)

def w (m r : ℕ) (a : Fin n) (G : Family n) (H : Row n → ℝ) (q : ℝ) (Y : Row n) :=
  (zed m r a G H Y+q)/lam m r

theorem parent_space (hr : 3 ≤ r) (hy : Y ∈ parents r a) :
    insert a Y ∈ space (r-1) (Fin n) := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
  have v : a ∉ Y := fun h => notMem_erase _ _ (sub h)
  exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem v,sz]; omega⟩

theorem outside_insert (a : Fin n) (Y : Row n) : (insert a Y)ᶜ = ground a \ Y := by
  ext i
  simp [ground]

theorem outside_nonempty (ht : 1 ≤ t) (h : t ≤ S.card) (hy : Y ∈ layer (t-1) S) :
    (S \ Y).Nonempty := card_pos.mp (by rw [extend_size ht h hy]; omega)

theorem parent_size (p : Frame m r M T) (hy : Y ∈ parents r a) :
    (ground a \ Y).card = m*r := by
  rw [← outside_insert]
  exact Low.outside p (parent_space p.hr hy)

theorem parent_global (p : Frame m r M T) (hy : Y ∈ parents r a)
    (F : Row n → ℝ) :
    parent (r-1) (ground a) (part a F) Y = extend (insert a Y) F := by
  have hr := p.hr
  have h := Peak.room p a
  rw [parent_eq (by omega) (by omega) hy,extend,outside_insert,layer,powersetCard_one,K5M2.avg_map]
  apply avg_congr
  intro i _
  change F (insert a (insert i Y)) = F (insert a Y ∪ {i})
  rw [union_singleton,insert_comm]

theorem zed_eq (p : Frame m r M T) (hy : Y ∈ parents r a) (G : Family n) (H : Row n → ℝ) :
    Low.Z m r G H (insert a Y) = zed m r a G H Y :=
  extend_affine (Low.off_room p (parent_space p.hr hy)) _ _ _

theorem zed_avg (p : Frame m r M T) (hy : Y ∈ parents r a) (G : Family n) (H : Row n → ℝ) :
    avg (ground a \ Y) (fun i => U m r a G H (insert i Y)) = zed m r a G H Y := by
  have hr := p.hr
  have h := Peak.room p a
  rw [← zed_eq p hy]
  exact (parent_eq (by omega : 1 ≤ r-1) (by omega) hy _).symm.trans
    (parent_global p hy (slack m r G H))

theorem w_id (p : Frame m r M T) (a : Fin n) (G : Family n) (H : Row n → ℝ)
    (q : ℝ) (Y : Row n) :
    lam m r*w m r a G H q Y = zed m r a G H Y+q :=
  mul_div_cancel₀ _ (lam_pos p.hm p.hr).ne'

theorem valid_insert (a : Fin n) (hi : i ∈ ground a \ Y) : i ∉ insert a Y :=
  fun h => (mem_insert.mp h).elim (mem_erase.mp (mem_sdiff.mp hi).1).1 (mem_sdiff.mp hi).2

theorem U_pos (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (h : 0 < part a H Y) (hi : i ∈ ground a \ Y) :
    0 ≤ U m r a G H (insert i Y) := by
  rw [Peak.U,part,insert_comm]
  exact (o.localizes p.hm (by have := p.hr; omega) p.ground ls _
    (o.insert h (valid_insert a hi))).1

theorem zed_pos (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (hy : Y ∈ parents r a) (h : 0 < part a H Y) :
    0 ≤ zed m r a G H Y := by
  rw [← zed_avg p hy]
  exact div_nonneg (sum_nonneg fun _ hi => U_pos p o ls h hi) (Nat.cast_nonneg _)

def Cover (m r : ℕ) (C B : ℝ) :=
  gap m r * (lowWeight m r/lowWeight (m+1) r)*(1-eMin m r) ≤ (1-xParam m)*C ∧
  lam m r ≤ (1-xParam m)*B

theorem insert_cap (p : Frame m r M T) (o : Pair (m+1) r G H) (ls : LSStatement m r)
    (hy : Y ∈ parents r a) (h : 0 < part a H Y) (hi : i ∈ ground a \ Y)
    (cap : Cover m r C B) (hq : 0 ≤ q) :
    U m r a G H (insert i Y)+q ≤ C+B*w m r a G H q Y := by
  have z := zed_pos p o ls hy h
  have u := Low.insert_le p o ls (parent_space p.hr hy) h (valid_insert a hi)
  rw [zed_eq p hy,insert_comm] at u
  have w0 : 0 ≤ w m r a G H q Y := div_nonneg (add_nonneg z hq) (lam_pos p.hm p.hr).le
  have b := mul_le_mul_of_nonneg_right cap.2 w0
  rw [w_id p] at b
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr
    ((x_half p.hm).trans_lt (by norm_num : (1:ℝ)/2 < 1)))).mp
  unfold Peak.U part
  linarith only [cap.1,b,u,mul_nonneg (x_pos p.hm).le hq]

#print axioms zed_avg
#print axioms U_pos
#print axioms insert_cap
end Erdos1020.Slice.LinkPrice
