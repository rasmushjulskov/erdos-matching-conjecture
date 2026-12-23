import Erdos1020General.PeakLastFinish
import Erdos1020General.PeakGoal

/-! One finite certificate for the last label on a band of ranks. Rank
three needs only the ordinary floor; the other ranks use the polygon. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.LinkPrice.Near
open Ordered Ordered.Sections
open Traces Traces.Peak Traces.Pencil.Calc Traces.Outer.Test
attribute [local instance] reals
variable {n m r i j : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

structure Pack where
  s : Baseline
  v : Cap Wire
  w : Wire

open scoped Arithmetic in
/-- The tariff uses only the last field, as an upper bound for the fees. -/
def free : Fees Wire := ⟨0,0,0,0,0,0,0,0,0,0,exact 100 1⟩

open scoped Arithmetic in
def ends (x : Pack) : Check :=
  (x.s.z.x2 ≤ₒ x.s.z.al₀*x.s.z.el) &&ₒ
  (x.s.z.el ≤ₒ x.w+x.s.z.Y*x.s.z.E) &&ₒ
  (1/10+x.s.z.y*x.s.z.Ep ≤ₒ x.v.eh)

def Pack.check (x : Pack) (i j : ℕ) : Bool :=
  (checkPlace 96 i j x.s.z).code && (checkLine x.s.z x.v x.s.c).code &&
    (checkDrift x.s.z x.s.c).code && (ends x).code

def Pack.base (x : Pack) : Bool := (checkCheckedStart x.s.z x.s.c x.s.z.el).code

open scoped Arithmetic in
def level (x : Pack) (u : Tariff Wire) : Check :=
  (u.V ≤ₒ (1-x.s.z.el)*x.v.L) &&ₒ (u.V ≤ₒ (1-x.v.eh)*x.v.level x.s.z x.v.eh)

def Pack.price (x : Pack) (u : Tariff Wire) (d : Burden Wire) : Bool :=
  Saved.priced x.s u d && (level x u).code

/-- No scene in the band has v < L(1-e) once the excess is at least w above its minimum. -/
def Closed (i j : ℕ) (x : Pack) : Prop :=
  ∀ {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}, Cuts i j r → Scene m r M T G H →
    x.w.value ≤ excess r G H-eMin (m+1) r →
    energy m r G H ≤ x.v.L.value*(1-excess r G H) → False

theorem find {x : Pack} (chk : x.check i j = true) (hi : 3 ≤ i) (t : Cuts i j r)
    (q : Scene m r M T G H) (l : x.w.value ≤ excess r G H-eMin (m+1) r)
    (k : energy m r G H ≤ x.v.L.value*(1-excess r G H)) :
    ∃ a P, Local m r M T G H a x.s.z.read x.v.read x.s.c.read P := by
  simp only [Pack.check,Bool.and_eq_true] at chk
  obtain ⟨⟨⟨s,f⟩,g⟩,y⟩ := chk
  have p := place (by norm_num) q.hm hi t s
  obtain ⟨y0,y1,y2⟩ := (ends x).sound y
  have a := mul_le_mul p.ylo p.emin p.ep.le (by positivity)
  have b := mul_le_mul p.yhi p.emax (p.ep.le.trans p.emin) (p.Y0.trans p.ys)
  have small := q.small
  change x.s.z.read.el ≤ x.w.value+x.s.z.read.Y*x.s.z.read.E at y1
  change 1/10+x.s.z.read.y*x.s.z.read.Ep ≤ x.v.read.eh at y2
  change _ ≤ eMin (m+1) r at a
  change eMin (m+1) r ≤ _ at b
  exact case q.f q.o q.ls p (Line.sound _ _ _ ((checkLine _ _ _).sound f))
    (Drift.sound _ _ ((checkDrift _ _).sound g)) y0
    (by linarith only [y1,a,l]) (by linarith only [y2,b,small]) k

theorem closed_base {x : Pack} (chk : x.check i j = true) (hi : 3 ≤ i)
    (b : x.base = true) : Closed i j x := by
  intro n m r M T G H t q l k
  obtain ⟨a,P,s⟩ := find chk hi t q l k
  exact s.ordinary (CheckedStart.sound _ _ _ ((checkCheckedStart _ _ _).sound b)) s.box.l

theorem closed {x : Pack} {u : Tariff Wire} {d : Burden Wire} (chk : x.check i j = true)
    (hi : 3 ≤ i) (b : x.price u d = true) : Closed i j x := by
  intro n m r M T G H t q l k
  obtain ⟨a,P,s⟩ := find chk hi t q l k
  simp only [Pack.price,Saved.priced,Bool.and_eq_true] at b
  obtain ⟨⟨⟨f,g⟩,h⟩,y⟩ := b
  have w := GoodTariff.sound _ _ u ((checkTariff _ _ u).sound f)
  obtain ⟨y0,y1⟩ := (level x u).sound y
  have p : Priced m r M T G H a x.s.z.read x.v.read x.s.b.read x.s.c.read P u.read d.read :=
    ⟨s,w,GoodBurden.sound _ _ u d ((checkBurden _ _ u d).sound g),y0,y1⟩
  exact p.impossible (profitable w s.p0 s.p1 (Homogeneous.signs s.p0 s.p1 h))

#print axioms find
#print axioms closed_base
#print axioms closed
end Erdos1020.Slice.LinkPrice.Near
