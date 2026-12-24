import Erdos1020General.PeakStep

/-! The deletion operator as four disjoint averages. Its energy form is the expected conditional covariance at the parent. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Peak
open Moments
variable {n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

variable {S B : Row n} {t j : ℕ} {u : Row n → ℝ}

def parent (t : ℕ) (S : Row n) (u : Row n → ℝ) :=
  K (S.card-t) S (K t S u)

def stay (t : ℕ) (S : Row n) (u : Row n → ℝ) :=
  K (S.card-t) S (K (t-1) S (parent t S u))

def grad (t : ℕ) (S : Row n) (u : Row n → ℝ) (X : Row n) :=
  time S.card t * (u X-stay t S u X)

theorem stay_form (t : ℕ) (S : Row n) (u v : Row n → ℝ) :
    dot (layer t S) (stay t S u) v =
    dot (layer (t-1) S) (parent t S v) (parent t S u) := by
  unfold stay
  rw [dotK,comm,dotK]
  rfl

theorem grad_form (t : ℕ) (S : Row n) (u v : Row n → ℝ) :
    dot (layer t S) (grad t S u) v = time S.card t *
      (dot (layer t S) u v-dot (layer (t-1) S) (parent t S v) (parent t S u)) := by
  unfold grad
  rw [scale,sub,stay_form]

theorem grad_symm (t : ℕ) (S : Row n) (u v : Row n → ℝ) :
    dot (layer t S) (grad t S u) v = dot (layer t S) (grad t S v) u := by
  rw [grad_form,grad_form,comm _ u v,comm (layer (t-1) S)]

theorem stay_inc (ht : 1 ≤ t) (h : 2*t ≤ S.card) (hu : Van S t j u)
    (hB : B ⊆ S) (hc : B.card ≤ j) :
    dot (layer t S) (stay t S u) (inc B) =
      returnRate S.card t B.card * dot (layer t S) u (inc B) := by
  have a := hu.applyK (l := S.card-t) le_rfl
  have b := a.applyK (l := t-1) (by omega)
  have c := b.applyK (l := S.card-t) (by omega)
  unfold stay parent
  rw [c.dotK_inc (by omega) hB hc,b.dotK_inc (by omega) hB hc,
    a.dotK_inc (by omega) hB hc,hu.dotK_inc le_rfl hB hc,
    Nat.sub_sub_self (by omega : t ≤ S.card)]
  unfold returnRate
  ring

theorem grad_inc (ht : 1 ≤ t) (h : 2*t ≤ S.card) (hu : Van S t j u)
    (hB : B ⊆ S) (hc : B.card ≤ j) :
    dot (layer t S) (grad t S u) (inc B) =
      level S.card B.card * dot (layer t S) u (inc B) := by
  unfold grad
  rw [scale,sub,stay_inc ht h hu hB hc]
  by_cases hb : B.card ≤ t
  · rw [← return_eq ht h hb]
    ring
  have z : dot (layer t S) u (inc B) = 0 := by
    unfold dot
    apply Eq.trans (b := avg (layer t S) (fun _ => (0:ℝ)))
    · apply avg_congr
      intro X hx
      have ne : ¬B ⊆ X := fun sub => hb ((card_le_card sub).trans_eq (mem_powersetCard.mp hx).2)
      simp [inc,ne]
    exact avg_const (powersetCard_nonempty.mpr (by omega)) _
  simp [z]

theorem grad_van (ht : 1 ≤ t) (h : 2*t ≤ S.card) (hu : Van S t j u) :
    Van S t j (grad t S u) := by
  intro B hB hc
  rw [grad_inc ht h hu hB hc.le,hu _ hB hc,mul_zero]

#print axioms grad_form
#print axioms grad_symm
#print axioms grad_inc
#print axioms grad_van
end Erdos1020.Slice.Traces.Peak
