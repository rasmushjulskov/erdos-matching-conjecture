import Erdos1020General.OuterMarkFacts

/-! Positive exterior links and positive lower weights both force upper singleton success. Apply the smaller matching theorem only on successful rows. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {q : ℕ} {e : Fin q ↪ Fin n} {i : Fin n} {Y Z : Row q}

theorem fail_mean (im : univ.map e = T) (M : Row n) (s : ℕ) (f : Row n → ℝ) :
    avg M (fun i => mean (s-1) (upperFail e f i)) = single s M f T := by
  rw [single_mean,← mean_pull im]
  unfold mean upperFail pull failed
  rw [avg_swap]

theorem fail_range (e : Fin q ↪ Fin n) (f : Row n → ℝ) (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (s : ℕ)
    (i : Fin n) : Probability s (upperFail e f i) :=
  fun _ _ => ⟨sub_nonneg.mpr (h _).2,sub_le_self _ (h _).1⟩

theorem linked_success (p : Frame m r M T) (o : Pair (m+1) r G H) (im : univ.map e = T)
    (hi : i ∈ M) (hy : Y ∈ space (r-1) (Fin q)) (z : 0 < parents (pull e (ind G)) Y) :
    upperFail e (ind G) i Y = 0 := by
  have sub := (mem_powersetCard.mp (image_row im hy)).1
  have imiss : i ∉ Y.map e := fun x => disjoint_left.mp p.order.disjoint hi (sub x)
  rw [parents,Clip.singleton_mean] at z
  have v : ∃ j ∈ Yᶜ, 0 < pull e (ind G) (insert j Y) := by
    by_contra! h
    exact (not_le.mpr z) (div_nonpos_of_nonpos_of_nonneg (sum_nonpos h) (by positivity))
  obtain ⟨j,hj,h⟩ := v
  have u := (decreasing_ind o.shifted).compare (p.order i hi (e j) (image_mem im j)) imiss
    (by simpa using mem_compl.mp hj)
  rw [pull,map_insert] at h
  have hit : insert i (Y.map e) ∈ G := by
    by_contra a
    simp [ind,a] at u
    exact (not_le.mpr h) (by simpa [ind] using u)
  simp [upperFail,ind,hit]

theorem lower_success (p : Frame m r M T) (o : Pair (m+1) r G H) (im : univ.map e = T)
    (hi : i ∈ M) (hy : Y ∈ space (r-1) (Fin q)) (hz : Z ∈ layer (r-1-1) Y)
    (b : upperFail e H i Z < 1) : upperFail e (ind G) i Y = 0 := by
  obtain ⟨sub,l⟩ := mem_powersetCard.mp (image_row im hy)
  have imiss : i ∉ Y.map e := fun x => disjoint_left.mp p.order.disjoint hi (sub x)
  have s : Z.map e ⊆ Y.map e := map_subset_map.mpr (mem_powersetCard.mp hz).1
  have j := insert_le o (insert_subset_insert i s) (by
    have hr := p.hr
    rw [card_insert_of_notMem imiss,card_insert_of_notMem (show i ∉ Z.map e from fun x => imiss (s x)),
      l,card_map,(mem_powersetCard.mp hz).2]
    omega)
  rw [upperFail] at b ⊢
  by_cases a : insert i (Y.map e) ∈ G
  · simp [ind,a]
  rw [ind,if_neg a] at j
  linarith only [b,j]

theorem marked_test (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement m r) (im : univ.map e = T) (pos : 0 < delta m r M T G H T)
    (hi : i ∈ M) (hy : Y ∈ space (r-1) (Fin q)) (b : upperFail e (ind G) i Y < 1) :
    (observe m r M T G H e).Accepted i Y := by
  have hit : insert i (Y.map e) ∈ G := by by_contra h; simp [upperFail,ind,h] at b
  have s := mark_pos p o ls hi (image_row im hy) hit
  have e1 := bar_price p G H
  have f := x_pos p.hm
  dsimp only [observe,report,Experiment.Accepted]
  rw [residual_identity (shape_image p im) pos _ _ _ _ hy,mean_bar p im,K_pull im,Report.shiftCost]
  unfold slack at s
  apply le_trans _ (add_le_add (div_le_div_of_nonneg_right
    (le_max_left (shiftAvg m r M T G H) 0) pos.le) le_rfl)
  field_simp
  rw [le_div_iff₀ f,zero_mul] at s
  linarith only [s,e1]

theorem successes (p : Frame m r M T) (o : Pair (m+1) r G H)
    (ls : LSStatement m r) (im : univ.map e = T) (pos : 0 < delta m r M T G H T) :
    Success r (report m r M T G H) (observe m r M T G H e) :=
  ⟨fail_mean im _ _ _,fail_mean im _ _ _,fun i _ => fail_range e _ (ind_range _) _ i,
    fun i _ => fail_range e _ o.range _ i,fun _ hi _ hy => marked_test p o ls im pos hi hy,
    fun _ hi _ hy => linked_success p o im hi hy,fun _ hi _ hy _ hz => lower_success p o im hi hy hz⟩

#print axioms fail_mean
#print axioms linked_success
#print axioms lower_success
#print axioms marked_test
#print axioms successes
end Erdos1020.Slice.Traces.Outer
