import Erdos1020General.PencilLocal

/-! An averaged inequality from the local forms, the boundary and the two spectral tests. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Pencil
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

structure Observes (r : ℕ) (o : Row n → Obs) (s : Point) (t : Spectra) : Prop where
  l : mean r (fun X => (o X).l) = 0
  x : mean r (fun X => (o X).x) = 0
  y : mean r (fun X => (o X).y) = 0
  d : mean r (fun X => (o X).D0 s) = 1-s.g
  v : mean r (fun X => (o X).v) = s.e
  ll : mean r (fun X => (o X).l * (o X).l) = t.I.a
  lx : mean r (fun X => (o X).l * (o X).x) = t.I.a
  ly : mean r (fun X => (o X).l * (o X).y) = t.I.b
  lz : mean r (fun X => (o X).l * (o X).z) = t.I.a
  lv : mean r (fun X => (o X).l * (o X).v) = t.I.b
  xx : mean r (fun X => (o X).x * (o X).x) = t.S.a
  xy : mean r (fun X => (o X).x * (o X).y) = t.S.b
  yy : mean r (fun X => (o X).y * (o X).y) = t.S.c
  zx : mean r (fun X => (o X).z * (o X).x) = t.N.a
  vx : mean r (fun X => (o X).v * (o X).x) = t.N.b
  zy : mean r (fun X => (o X).z * (o X).y) = t.N.b
  vy : mean r (fun X => (o X).v * (o X).y) = t.N.c

namespace Observes

variable {o : Row n → Obs} {s : Point} {t : Spectra} {a : Control}

theorem integrate (h : Observes r o s t) (a : Control) :
    mean r (fun X => (o X).raw s a) = s.h*t.I.a + a.net s t := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hi,hj,hk,hl,hm,hn,hp,hq,hu,hw⟩ := h
  unfold mean at *
  simp only [Obs.raw,avg_add,avg_sub,avg_mul_left,ha,hb,hc,hd,he,hf,hg,hi,hj,hk,
    hl,hm,hn,hp,hq,hu,hw,Control.net,Control.fixed,Sym.charge]
  ring

theorem net (h : Observes r o s t) (b : 0 < s.b) (v : a.Valid s)
    (ok : ∀ X ∈ space r (Fin n), (o X).Allowed s)
    (test : s.h*t.I.a ≤ mean r (fun X => (o X).boundary s)) :
    0 ≤ a.net s t := by
  have ha : mean r (fun X => (o X).boundary s) ≤ mean r (fun X => (o X).raw s a) :=
    avg_mono fun X hx => (o X).pay s a b (ok X hx) v
  rw [h.integrate] at ha
  linarith only [test,ha]

theorem bound {cap : ℝ} (h : Observes r o s t) (b : 0 < s.b) (c : 0 < 1+s.c)
    (ok : ∀ X ∈ space r (Fin n), (o X).Allowed s)
    (test : s.h*t.I.a ≤ mean r (fun X => (o X).boundary s))
    (band : t.Banded s.c s.d s.C) (v : a.Valid s) (price : 0 < a.slack s cap) :
    t.I.a < cap :=
  v.cap c band (h.net b v ok test) price

end Observes

#print axioms Observes.integrate
#print axioms Observes.net
#print axioms Observes.bound
end Erdos1020.Slice.Traces.Pencil
