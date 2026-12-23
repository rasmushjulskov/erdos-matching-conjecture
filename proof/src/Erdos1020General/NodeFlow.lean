import Erdos1020General.NodeJensen

/-! The income of the price at a parent. The error linear in the change of the slack is retained until after averaging. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {p : Data} {b₀ : ℝ}

def jump (m r : ℕ) (G : Family n) (H : Row n → ℝ) := Outer.increment (linear m r G H)
def wobble (m r : ℕ) (G : Family n) (H : Row n → ℝ) := Outer.increment (tail m r G H)

def expense (p : Data) (k m r : ℕ) (b₀ : ℝ) :=
  p.K k b₀ ((1+xParam m^2)/(1-xParam m)) (xParam m/(1-xParam m))

theorem slack_split (m r : ℕ) (G : Family n) (H : Row n → ℝ) (hy : 1 ≤ Yᶜ.card) (X : Row n) :
    slack m r G H X-Low.Z m r G H Y = jump m r G H X Y+wobble m r G H X Y := by
  have he := extend_constant (Y := Y) hy (avgSlack m r G H)
  unfold jump wobble Outer.increment tail Low.Z extend
  unfold extend at he
  rw [avg_sub,avg_sub,he]
  ring

variable (q : Scene m r M T G H)
include q

theorem slack_range (hy : Y ∈ space (r-1) (Fin n)) (pos : 0 < H Y)
    (hx : X ∈ space r (Fin n)) (sub : Y ∈ layer (r-1) X) :
    slack m r G H X-Low.Z m r G H Y ≤
      (1+xParam m^2)/(1-xParam m)+xParam m/(1-xParam m)*Low.Z m r G H Y := by
  have hr := q.f.hr
  have hm := q.hm
  obtain ⟨i,out,rfl⟩ := difference_one (by omega) hx sub
  have x0 := sub_pos.mpr (lt_of_le_of_lt (x_half q.f.hm) (by norm_num : (1:ℝ)/2 < 1))
  have u := Low.insert_le q.f q.o.toPair q.ls hy pos out
  have v := ratio_le (by omega : 4 ≤ m) hr
  have e := (compare_low q.f.hm hr).1
  have s : (1+xParam m^2)*(1-eMin (m+1) r) ≤ 1+xParam m^2 :=
    mul_le_of_le_one_right (by positivity) (by linarith only [e])
  rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ x0]
  linarith only [u,v,s]

theorem income_point (a : Match p m r G H) (k : ℕ)
    (hy : Y ∈ space (r-1) (Fin n)) (hx : X ∈ space r (Fin n)) (sub : Y ∈ layer (r-1) X)
    (cap : |jump m r G H X Y| ≤ b₀) :
    let z := Low.Z m r G H Y
    let c := jump m r G H X Y
    let w := wobble m r G H X Y
    H Y*(odds m r*(p.H k z c+p.line k z c*w-expense p k m r b₀*w^2)) ≤
      earning p k m r G H X Y := by
  dsimp only
  rcases (q.o.range Y).1.eq_or_lt with e|e
  · simp [earning,← e]
  have hr := q.f.hr
  have u := card_pos.mpr (Clip.space_free q.f.within hy)
  have z := parent0 q hy e
  have t := slack_split m r G H u X
  have g := slack_range q hy e hx sub
  have x := x_pos q.f.hm
  have x0 := sub_pos.mpr (lt_of_le_of_lt (x_half q.f.hm) (by norm_num : (1:ℝ)/2 < 1))
  have s := (p.valid k _ z).stability (q := slack m r G H X-Low.Z m r G H Y)
    (by rw [add_sub_cancel]; exact through q hy e hx sub) cap (div_nonneg (by positivity) x0.le)
    (div_nonneg x.le x0.le) g
  rw [add_sub_cancel,show slack m r G H X-Low.Z m r G H Y-jump m r G H X Y =
    wobble m r G H X Y by linarith only [t]] at s
  have h : flow m r G H X Y-eps m r G H Y =
      odds m r*(p.theta (Low.Z m r G H Y)-jump m r G H X Y) := by
    have o : odds m r*p.theta (Low.Z m r G H Y) = Low.Z m r G H Y := by
      rw [Data.theta,a.tau]
      exact mul_div_cancel₀ _ (odds_pos q.f.hm hr).ne'
    have w0 := odds_more m hr
    have w1 := w_id q.f.hm hr G H Y
    rw [flow_insert q.f G H hy,Low.noise]
    change _ + (_ + odds m r*wobble m r G H X Y) - _ = _
    linear_combination -(odds m r)*t - w m r G H Y*w0 + (1+odds m r)*w1 - o
  rw [earning,h]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s (odds_pos q.f.hm hr).le)
    e.le).trans
  exact le_of_eq (by unfold weight; ring)

#print axioms slack_split
#print axioms slack_range
#print axioms income_point
end Erdos1020.Slice.Traces.Peak.Nodes
