import Erdos1020General.TraceMap

/-! The two exterior functions satisfy the fourth moment model as soon
as one has the point link inequality. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

def Links (m r : ℕ) (G : Family n) (H : Row n → ℝ) (T : Row n) :=
  ∀ i ∈ T, link r (gain m r G H) T i ≤ 7/3*mass m r G H T

theorem Frame.model (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m r) (hm : 15 ≤ m)
    (h : Links m r G H T) {e : Fin T.card ↪ Fin n} (im : univ.map e = T) :
    Exterior.Model r (pull e (gain m r G H)) (pull e (deficit m r (T.card-r) M G H))
      (fee m r) (keep m r) := by
  have hr := p.hr
  have z := p.mass_pos o.toPair hit
  have u := keep_range p.hm hr
  have a := adj_cap hm hr
  refine ⟨⟨?_,?_,?_⟩,p.large hm,⟨u.1,u.2.1⟩,?_,?_,?_,?_,p.fee_lower hm⟩
  · intro X hx
    have r0 := p.gain_range o.toPair (image_row im hx)
    exact ⟨r0.1,r0.2.trans (ind_range G _).2⟩
  · intro X _
    exact p.deficit_range o.toPair hm _
  · rw [mean_pull im,mean_pull im,p.mean_deficit]
    exact (p.deficit_bound o).trans (mul_le_mul_of_nonneg_right a.1 z.le)
  · rw [mean_pull im]
    exact z
  · intro i
    rw [siteMean_link (by omega),link_pull im,mean_pull im]
    exact h _ (image_mem im i)
  · intro X hx pos
    rw [K_pull im,K_pull im]
    exact p.local_test o.toPair ls (image_row im hx) pos
  rw [mean_pull im,mean_pull im,p.mean_deficit]
  exact (p.deficit_bound o).trans (mul_le_mul_of_nonneg_right a.2 z.le)

theorem Frame.gap (p : Frame m r M T) (o : OnLine (m+1) r G H)
    (hit : ∃ X ∈ G, X ⊆ T) (ls : LSStatement m r) (hm : 15 ≤ m)
    (h : Links m r G H T) :
    1/25 < mass m r G H T ∧ (5 ≤ r → 1/20 < mass m r G H T) := by
  let e := (T.orderEmbOfFin rfl).toEmbedding
  have im : univ.map e = T := map_orderEmbOfFin_univ _ _
  have g := p.model o hit ls hm h im
  rw [mass,← mean_pull im]
  exact ⟨g.floor p.hr,g.strong⟩

theorem Frame.lower_mean (p : Frame m r M T) (o : Pair (m+1) r G H) :
    avg (layer (r-1) T) H ≤ avg (layer r T) (ind G) := by
  have h := p.room
  have hr := p.hr
  rw [← avg_inc_marginal (show r ≤ T.card by omega) (Nat.sub_le r 1)]
  exact avg_mono fun X hx => (o.lift (by omega) (in_space hx)).2

theorem Frame.compare (p : Frame m r M T) (o : Pair (m+1) r G H) (hm : 4 ≤ m) :
    17/20*mass m r G H T ≤
      Score m (r-1) (avg (layer r T) (ind G)) (avg (layer (r-1) T) H) := by
  have hr := p.hr
  have t := p.room
  have a := lower_third (by omega : 2 ≤ m+1) (by omega : 2 ≤ r)
  have b := Weights.upper hm (by omega : 2 ≤ r-1)
  have u := p.lower_mean o
  have g : 17/20*(1-lowerFail (m+1) r) ≤ 1-lowWeight m (r-1) := by linarith only [a,b]
  rw [gain_mean (by omega),Score,upWeight]
  linarith only [mul_le_mul_of_nonneg_right g (sub_nonneg.mpr u),
    (avg_range (S := layer (r-1) T) fun X _ => o.range X).1]

theorem large_window (hm : 15 ≤ m) (hr : 3 ≤ r) (pop : n = (m+1)*r-1)
    (o : Obstruction (m+1) r G H) (ls : LSStatement m r)
    (h : Links m r G H (ext n (m+1))) :
    3/100 < exteriorAverage (m+1) r G H ∧
      1/(2*((m:ℝ)+1)) < exteriorAverage (m+1) r G H := by
  have p := initial (by omega) hr pop
  obtain ⟨X,hx,off⟩ := o.exterior
  have hit : ∃ Y ∈ G, Y ⊆ ext n (m+1) :=
    ⟨X,hx,fun i hi => mem_filter.mpr ⟨mem_univ _,off i hi⟩⟩
  have a := (p.gap o.toOnLine hit ls hm h).1
  have b := p.compare o.toPair (by omega)
  have u : 1/(2*((m:ℝ)+1)) ≤ 1/32 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [show (15:ℝ) ≤ m by exact_mod_cast hm])
  unfold exteriorAverage
  rw [Nat.add_sub_cancel]
  constructor <;> linarith only [a,b,u]

#print axioms Frame.model
#print axioms Frame.gap
#print axioms large_window
end Erdos1020.Slice.Traces
