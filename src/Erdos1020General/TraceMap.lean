import Erdos1020General.TraceLocal
import Erdos1020General.ExteriorSqueeze

/-! Relabel an arbitrary exterior population by an initial interval.
The link, the nested averaging operator and the disjoint averaging
operator all commute with the relabelling. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q r : ℕ} {T : Row n} {e : Fin q ↪ Fin n}

def pull (e : Fin q ↪ Fin n) (f : Row n → ℝ) (X : Row q) := f (X.map e)

def link (r : ℕ) (f : Row n → ℝ) (T : Row n) (i : Fin n) :=
  avg (layer (r-1) (T.erase i)) (fun A => f (insert i A))

theorem image_mem (im : univ.map e = T) (i : Fin q) : e i ∈ T := by
  rw [← im]
  exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem image_row (im : univ.map e = T) {X : Row q} (h : X ∈ space r (Fin q)) :
    X.map e ∈ layer r T := by
  rw [← im,layer,mem_powersetCard,map_subset_map,card_map]
  exact mem_powersetCard.mp h

theorem mean_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) :
    mean r (pull e f) = avg (layer r T) f := by
  rw [← im,K5M2.avg_layer_map]
  rfl

theorem nested_pull (e : Fin q ↪ Fin n) (r : ℕ) (f : Row n → ℝ) :
    pull e (nested r f) = nested r (pull e f) := by
  ext X
  exact K5M2.avg_layer_map X e r f

theorem K_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) (X : Row q) :
    K r univ (pull e f) X = K r T f (X.map e) := by
  rw [← im,K,K,← Finset.map_sdiff,K5M2.avg_layer_map]
  rfl

theorem link_pull (im : univ.map e = T) (r : ℕ) (f : Row n → ℝ) (i : Fin q) :
    link r (pull e f) univ i = link r f T (e i) := by
  rw [← im,link,link,← map_erase,K5M2.avg_layer_map]
  simp only [pull,map_insert]

theorem condition {i : Fin n} (hi : i ∈ T) (hr : 1 ≤ r) (f : Row n → ℝ) :
    avg (layer r T) f = ((r:ℝ)/T.card)*link r f T i +
      (1-(r:ℝ)/T.card)*avg (layer r (T.erase i)) f := by
  have a := avg_insert (T.erase i) i (notMem_erase i T) r hr f
  have g : ((T.erase i).card:ℝ)+1 = T.card := by
    exact_mod_cast card_erase_add_one hi
  rw [insert_erase hi,g] at a
  exact a

theorem siteMean_link (hr : 1 ≤ r) (f : Row n → ℝ) (i : Fin n) :
    siteMean r f i = link r f univ i := by
  have nz : 0 < n := i.pos
  have pos : 0 < (r:ℝ)/n := by positivity
  have t := condition (mem_univ i) hr (fun X => f X * atLabel i X)
  have empty : avg (layer r (univ.erase i)) (fun X => f X * atLabel i X) = 0 := by
    rw [avg,sum_eq_zero,zero_div]
    intro X hx
    have miss : i ∉ X := fun h => notMem_erase i univ ((mem_powersetCard.mp hx).1 h)
    simp [atLabel,miss]
  rw [empty,mul_zero,add_zero,card_univ,Fintype.card_fin] at t
  rw [siteMean,site,ip,EMC.Spec.dot,space,t,mul_div_cancel_left₀ _ pos.ne']
  simp [link,atLabel]

#print axioms K_pull
#print axioms link_pull
#print axioms siteMean_link
end Erdos1020.Slice.Traces
