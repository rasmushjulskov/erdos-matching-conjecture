import Erdos1020General.TracePascal

/-! A selected exterior role saves the whole baseline miss cost.
Otherwise failures among the earlier roles pay at the secant price. -/

open Finset EMC
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n q m s : ℕ} {M T X : Row n} {G : Family n} {f : Row n → ℝ} {i : Fin n}

def failed (M : Row n) (f : Row n → ℝ) (X : Row n) :=
  avg M fun j => 1-f (insert j X)

theorem failed_range (h : ∀ X, 0 ≤ f X ∧ f X ≤ 1) (M X : Row n) :
    0 ≤ failed M f X ∧ failed M f X ≤ 1 :=
  avg_range fun _ _ => ⟨sub_nonneg.mpr (h _).2,sub_le_self _ (h _).1⟩

theorem single_mean (M T : Row n) (s : ℕ) (f : Row n → ℝ) :
    single s M f T = avg (layer (s-1) T) (failed M f) := by
  unfold single block
  rw [avg_swap]
  refine avg_congr fun X _ => ?_
  rw [layer,powersetCard_one,K5M2.avg_map]
  simp [failed]

theorem failed_ind (hm : 1 ≤ M.card) (G : Family n) (X : Row n) :
    failed M (ind G) X = 1-((accepts M G X).card:ℝ)/M.card := by
  rw [failed,avg_sub,avg_const (card_pos.mp hm)]
  simp only [avg,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one,accepts]

theorem discount (hm : 1 ≤ M.card) (room : M.card+X.card ≤ q) (hi : i ∉ M)
    (all : insert i X ∈ G → ∀ j ∈ M, insert j X ∈ G) :
    exclude q (insert i M) G X + endpoint q X.card M.card * ind G (insert i X) ≤
      endpoint q X.card M.card + (1-endpoint q X.card M.card)*failed M (ind G) X := by
  rw [exclude,card_insert_of_notMem hi]
  by_cases hit : insert i X ∈ G
  · have eq : accepts (insert i M) G X = insert i M := by
      exact filter_true_of_mem fun j hj => by
        rcases mem_insert.mp hj with rfl | inM
        · exact hit
        exact all hit j inM
    have e : accepts M G X = M := filter_true_of_mem (all hit)
    have pos : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
    rw [eq,card_insert_of_notMem hi,response,ite_eq_left rfl,failed_ind hm,e,div_self pos.ne']
    simp [ind,hit]
  have eq : accepts (insert i M) G X = accepts M G X := by simp [accepts,filter_insert,hit]
  have le : (accepts M G X).card ≤ M.card := card_filter_le _ _
  have g := response_line le room (Nat.lt_succ_self _)
  have pos : 0 < (M.card:ℝ) := by exact_mod_cast (show 0 < M.card by omega)
  rw [eq,failed_ind hm,ind,ite_eq_right hit]
  field_simp
  linarith only [g]

theorem mean_discount (hm : 1 ≤ M.card) (room : M.card+(s-1) ≤ (T.erase i).card)
    (ord : Earlier M T) (hi : i ∈ T) (dec : Decreasing (ind G)) :
    let b := endpoint (T.erase i).card (s-1) M.card
    avg (layer (s-1) (T.erase i)) (exclude (T.erase i).card (insert i M) G) +
      b*link s (ind G) T i ≤ b + (1-b)*single s M (ind G) (T.erase i) := by
  have ne := powersetCard_nonempty.mpr (show s-1 ≤ (T.erase i).card by omega)
  have off : i ∉ M := disjoint_right.mp ord.disjoint hi
  dsimp only
  rw [single_mean,link,← avg_mul_left,← avg_mul_left,← avg_add]
  refine le_trans (b := avg (layer (s-1) (T.erase i)) (fun X =>
    endpoint (T.erase i).card (s-1) M.card +
      (1-endpoint (T.erase i).card (s-1) M.card)*failed M (ind G) X)) ?_
    (by rw [avg_add,avg_const ne])
  refine avg_mono fun X hx => ?_
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hx
  have ok : insert i X ∈ G → ∀ j ∈ M, insert j X ∈ G := by
    intro hit j hj
    have ji := ord j hj i hi
    have x : i ∉ X := fun a => notMem_erase i T (sub a)
    have z : j ∉ X := fun a => disjoint_left.mp ord.disjoint hj (mem_of_mem_erase (sub a))
    by_contra miss
    have e := dec.compare ji z x
    norm_num [ind,hit,miss] at e
  simpa only [sz] using discount hm (by omega : M.card+X.card ≤ (T.erase i).card) off ok

#print axioms single_mean
#print axioms mean_discount
end Erdos1020.Slice.Traces
