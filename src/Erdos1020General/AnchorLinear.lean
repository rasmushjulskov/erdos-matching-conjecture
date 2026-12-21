import Erdos1020General.AnchorCount

/-! Any feature depending only on the count projects onto a multiple
of the centered count. This determines all entries for the two masks. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces
variable {n m r : ℕ} {M T : Row n} {i j : Fin n}

theorem Frame.within (p : Frame m r M T) : r < n :=
  have h := p.hr
  (off_size p.hm (by omega) p.ground).2.1

theorem Frame.number_var (p : Frame m r M T) :
    0 < cov r (number M) (number M) := by
  have hr := p.hr
  have hm := p.hm
  have t := p.ground
  have g : m < n := by have := Nat.mul_le_mul_left (m+1) hr; omega
  have nz : 0 < n := by omega
  rw [number_variance (by omega) p.within,p.size]
  exact mul_pos (mul_pos p.kap_pos (by positivity))
    (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by exact_mod_cast g)))

theorem count_same (hr : 1 ≤ r) (hn : r < n) (h : i ∈ M ↔ j ∈ M) (F : ℕ → ℝ) :
    coeff r (fun X => F (countMark M X)) i = coeff r (fun X => F (countMark M X)) j := by
  rw [← sub_eq_zero,coeff_sub_eq_delta hr (by simpa : r < Fintype.card (Fin n)),delta,
    avg,sum_eq_zero,zero_div]
  intro X hx
  have e : number M (insert i X) = number M (insert j X) := by
    rw [number_lin,lin,lin,sum_insert (absent_pair hx).1,sum_insert (absent_pair hx).2]
    simp only [atLabel,h]
  unfold number at e
  have b := Nat.cast_injective (R := ℝ) e
  rw [b,sub_self]

theorem Frame.count_proj (p : Frame m r M T) (F : ℕ → ℝ) :
    let f := fun X => F (countMark M X)
    ∃ a : ℝ, ∀ g : Row n → ℝ, linearGram r f g = a * cov r g (number M) := by
  obtain ⟨i,hi⟩ := p.nonempty.1
  obtain ⟨j,hj⟩ := p.nonempty.2
  have h := p.hr
  have hr : 1 ≤ r := by omega
  have jn := disjoint_right.mp p.order.disjoint hj
  let f := fun X => F (countMark M X)
  let a := coeff r f i - coeff r f j
  have e (x) : coeff r f x = a*atLabel x M + coeff r f j := by
    by_cases v : x ∈ M
    · have eq : coeff r f x = coeff r f i := count_same hr p.within (by simp [v,hi]) F
      simp [eq,a,atLabel,v]
    have eq : coeff r f x = coeff r f j := count_same hr p.within (by simp [v,jn]) F
    simp [eq,atLabel,v]
  refine ⟨a,fun g => ?_⟩
  change linearGram r f g = _
  rw [scalar_gram hr p.within,number_cov hr p.within]
  rw [sum_congr rfl (fun x _ => congrArg (· * coeff r g x) (e x))]
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,sum_coeff,mul_zero,
    add_zero,atLabel,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
  ring

theorem gram_flip (r : ℕ) (f g : Row n → ℝ) : linearGram r f g = linearGram r g f :=
  comm _ _ _

theorem mask_count (r : ℕ) (M : Row n) (d : ℕ) :
    cov r (mask M d) (number M) = mean r (mask M d)*((d:ℝ)-mean r (number M)) := by
  rw [cov,mul_sub]
  congr 1
  unfold ip dot mean
  rw [← avg_mul_right]
  refine avg_congr fun X _ => ?_
  unfold mask
  split
  · rename_i h
    rw [number,h]
  simp

theorem Frame.mask_proj (p : Frame m r M T) (d : ℕ) (g : Row n → ℝ) :
    linearGram r (mask M d) g =
      mean r (mask M d)*((d:ℝ)-mean r (number M))*cov r g (number M)/
        cov r (number M) (number M) := by
  have h := p.hr
  obtain ⟨a,ha⟩ : ∃ a : ℝ, ∀ g : Row n → ℝ, linearGram r (mask M d) g =
      a * cov r g (number M) := p.count_proj (fun x => if x = d then 1 else 0)
  rw [ha g,eq_div_iff p.number_var.ne',← mask_count,
    ← number_gram (by omega) p.within M (mask M d),gram_flip,ha]
  ring

#print axioms Frame.number_var
#print axioms Frame.count_proj
#print axioms Frame.mask_proj
end Erdos1020.Slice.Traces
