import Erdos1020General.TraceSign

/-! Exact rational data for ranks two through seven, and one interval
for all ranks at least eight, for each of the twelve small role counts. -/

namespace Erdos1020.Slice.Traces

structure Cell where
  bl : ℚ
  bh : ℚ
  d : ℚ
  f : ℚ
  el : ℚ
  eh : ℚ
  yl : ℚ
  yh : ℚ

def finiteF (m t : ℕ) : ℚ :=
  (((m*t-1)-(m-1)).descFactorial (t-1):ℚ)/(m*t-1).descFactorial (t-1)

def limitF (m : ℕ) : ℚ := 1/(1+1/((m-1:ℕ):ℚ))^(m-1)

def cell (m t : ℕ) : Cell :=
  let f := finiteF m t
  let e := finiteF (m+1) (t+1)
  let y := 1/(t:ℚ)
  if t=8 then
    let l := limitF m
    ⟨if m=3 then 3/7 else (1-y)*l/(1-y*l),l,l,f,limitF (m+1),e,0,y⟩
  else
    let d := (1-y)*f
    let b := d/(1-y*f)
    ⟨b,b,d,f,e,e,y,y⟩

def piFloor (m : ℕ) : ℚ := if m=3 then 1/25 else 1/(2*((m:ℚ)+1))
def wFloor (m t : ℕ) : ℚ := if m=3 then 1/30 else if t<4 then 1/25 else 1/20
def amp (m : ℕ) : ℚ := if m=3 then 1 else 3/4

def Cell.factor (v : Cell) := max 1 ((1-v.el)/(1-v.bh))

def Cell.cost (v : Cell) (m h : ℕ) :=
  max ((1-v.bl)*(m*max (v.d^h) (1/(m:ℚ)))/((1-v.eh)*(1+v.yl)))
    (v.bh*(m*max (v.f^h) (1/(m:ℚ)))*(m+v.yh)/(m*v.el))

def Cell.priced (v : Cell) (m h : ℕ) (c : ℚ) : Prop :=
  0 ≤ c ∧
  (1-v.bl)*(m*max (v.d^h) (1/(m:ℚ))) ≤ c*((1-v.eh)*(1+v.yl)) ∧
  v.bh*(m*max (v.f^h) (1/(m:ℚ)))*(m+v.yh) ≤ c*(m*v.el)

instance (v : Cell) (m h : ℕ) (c : ℚ) : Decidable (v.priced m h c) := by
  unfold Cell.priced; infer_instance

def Cell.check (v : Cell) (m t : ℕ) : Prop :=
  let a := v.factor
  let c := v.cost m 1
  let j := v.cost m 2
  let q := max (a*piFloor m) (wFloor m t)
  let d := (m:ℚ)+1/2
  let u := amp m ^ 2 * a
  let s := m*v.bl-d*q*c
  1 ≤ a ∧ 1-v.el ≤ a*(1-v.bh) ∧ v.priced m 1 c ∧ v.priced m 2 j ∧
    0 < s ∧ u*(j-q*c^2) < s^2 ∧ u*c ≤ d*s

instance (v : Cell) (m t : ℕ) : Decidable (v.check m t) := by
  unfold Cell.check; dsimp only; infer_instance

set_option maxHeartbeats 4000000 in
theorem signs_table {m t : ℕ} (hm : 3 ≤ m) (um : m ≤ 14) (ht : 2 ≤ t) (ut : t ≤ 8) :
    (cell m t).check m t := by
  interval_cases m <;> interval_cases t <;> decide +kernel

#print axioms signs_table
end Erdos1020.Slice.Traces
