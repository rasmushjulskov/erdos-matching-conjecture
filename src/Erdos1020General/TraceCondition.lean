import Erdos1020General.TraceSingleton

/-! Conditional gain at a fixed exterior point. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ} {i : Fin n}

def dropRate (m r : ℕ) := (1+xParam m)/r

theorem siteMean_nested (hr : 2 ≤ r) (hn : r ≤ n) (H : Row n → ℝ) (i : Fin n) :
    let a := (n:ℝ)/(r*extensions n r)
    siteMean r (nested (r-1) H) i =
      (1-a)*siteMean (r-1) H i + a*mean (r-1) H := by
  have v := extensions_pos hn
  have h : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  have g : 0 < n := by omega
  dsimp only [siteMean]
  rw [site_lift (by omega) hn,Nat.cast_sub (show 1 ≤ r by omega),Nat.cast_one]
  field_simp
  unfold extensions
  ring

theorem Frame.drop_rate (p : Frame m r M T) :
    (T.card:ℝ)/(r*extensions T.card r) = dropRate m r := by
  have hm := p.hm
  have hr := p.hr
  have u := p.room
  have e := p.after_real
  rw [Nat.cast_sub (by omega : r ≤ T.card)] at e
  have g : 0 < (r:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < r by omega))
  rw [extensions,e,p.pop,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one,dropRate,xParam]
  field_simp

theorem Frame.link_nested (p : Frame m r M T) (hi : i ∈ T) (H : Row n → ℝ) :
    link r (nested (r-1) H) T i =
      (1-dropRate m r)*link (r-1) H T i + dropRate m r*avg (layer (r-1) T) H := by
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  obtain ⟨j,_,rfl⟩ := mem_map.mp (show i ∈ univ.map e from im.symm ▸ hi)
  have hr := p.hr
  have g := p.room
  have a := siteMean_nested (by omega : 2 ≤ r) (by omega : r ≤ T.card) (pull e H) j
  dsimp only at a
  rw [siteMean_link (by omega),siteMean_link (by omega),← nested_pull,
    link_pull im,link_pull im,mean_pull im,p.drop_rate] at a
  exact a

theorem Frame.link_gain (p : Frame m r M T) (hi : i ∈ T) (G : Family n) (H : Row n → ℝ) :
    link r (gain m r G H) T i =
      (1-lowerFail (m+1) r)*link r (ind G) T i +
      lowerFail (m+1) r*((1-dropRate m r)*link (r-1) H T i +
        dropRate m r*avg (layer (r-1) T) H) := by
  rw [← p.link_nested hi H]
  unfold gain blend link
  rw [avg_add,avg_mul_left,avg_mul_left]

theorem Frame.mass_floor (p : Frame m r M T) (o : Pair (m+1) r G H) :
    avg (layer (r-1) T) H ≤ mass m r G H T := by
  have a := p.hm
  have b := p.hr
  have u := p.room
  have e := lower_lt (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  rw [gain_mean (by omega)]
  linarith only [mul_le_mul_of_nonneg_left (p.lower_mean o) (sub_nonneg.mpr e.le)]

theorem Frame.relax_link (p : Frame m r M T) (o : Pair (m+1) r G H) (hi : i ∈ T) :
    link r (gain m r G H) T i ≤
      (1-lowerFail (m+1) r)*link r (ind G) T i +
      lowerFail (m+1) r*link (r-1) H T i +
      lowerFail (m+1) r*dropRate m r*mass m r G H T := by
  have a := p.hm
  have b := p.hr
  have e := lower_pos (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have x := x_pos (by omega : 2 ≤ m)
  have g : 0 ≤ link (r-1) H T i := (avg_range fun Y _ => o.range _).1
  have z : 0 ≤ lowerFail (m+1) r*dropRate m r := by unfold dropRate; positivity
  rw [p.link_gain hi]
  linarith only [mul_le_mul_of_nonneg_left (p.mass_floor o) z,mul_nonneg z g]

#print axioms Frame.link_gain
#print axioms Frame.relax_link
end Erdos1020.Slice.Traces
