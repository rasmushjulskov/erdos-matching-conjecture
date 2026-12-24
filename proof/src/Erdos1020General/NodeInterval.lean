import Erdos1020General.NodeMarks

/-! Finite certificates for a range of the variance under a common bound on the labels. -/

open Finset
noncomputable section
namespace Erdos1020.Slice.Traces.Peak.Nodes

open EMC EMC.Spec Moments Ordered.Sections Low
open Pencil.Calc Outer.Test Low.Test Peak.Test
variable {n m r k : ℕ} {M T X Y : Row n} {G : Family n} {H : Row n → ℝ}
variable {i : ℕ}

/-! All recorded numbers are natural numbers over a common denominator. -/
def unitQ (a : ℕ) : Wire := exact a Table.Q

theorem unitQ_value (a : ℕ) : (unitQ a).value = (a:ℝ)/(Table.Q:ℝ) := rfl
theorem unitQ_nn (a : ℕ) : 0 ≤ (unitQ a).value := by rw [unitQ_value]; positivity

def Piece.scale (w : Piece ℕ) : Piece Wire :=
  ⟨unitQ w.V,unitQ w.M,unitQ w.C,unitQ w.S,unitQ w.N,unitQ w.c,unitQ w.h,unitQ w.D,unitQ w.th,
   unitQ w.dl,unitQ w.u,unitQ w.t,unitQ w.j,unitQ w.Y,unitQ w.P,unitQ w.E,unitQ w.l,unitQ w.r,
   unitQ w.T0,unitQ w.W,unitQ w.T,unitQ w.be,unitQ w.kp,unitQ w.K,unitQ w.km,unitQ w.Vy,unitQ w.s,unitQ w.Bf,
   unitQ w.ta,unitQ w.a,unitQ w.b,unitQ w.w1,unitQ w.J0,unitQ w.J1,unitQ w.om,unitQ w.X⟩

theorem signs (w : Piece ℕ) : Signs w.scale.read := by
  constructor <;> exact unitQ_nn _

def Piece.input (w : Piece ℕ) : Table.Input := ⟨w.Y,w.j,w.u,w.t,w.C⟩
def Piece.output (w : Piece ℕ) : Table.Output := ⟨w.P,w.E,w.l,w.r,w.T0,w.W⟩

/-! The optional record of the marked cap: its mean, its vertex and its multiplier. -/
structure Fit (α : Type) where
  q : α
  t : α
  K : α

structure Room (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (s L : ℝ) (w : Piece ℝ) (a : Fit ℝ) :
    Prop where
  s0 : 0 ≤ s
  L0 : 0 < L
  S : z.f*s ≤ w.S
  h : w.h ≤ b.hl ∨ w.h*L ≤ (1-g.B)*w.V
  cap : w.S ≤ w.C ∨ (1 ≤ a.K ∧ 0 ≤ b.S-g.f*(13/50) ∧ z.f*(b.S-g.f*(13/50)) ≤ a.q ∧
    a.t^2 ≤ (a.K-1)*(z.Y*w.V) ∧ s^2+2*s*a.t ≤ (a.K+z.Y/(g.U*(1+1/96)))*(g.R*w.V) ∧
    0 ≤ a.t ∧ (a.q*a.K-2*a.t)*w.C+w.j*w.M ≤ w.C^2)

open scoped Arithmetic in
def checkRoom (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (s L : Wire) (w : Piece Wire)
    (a : Fit Wire) : Check :=
  (0 ≤ₒ s) &&ₒ
  (0 <ₒ L) &&ₒ
  (z.f*s ≤ₒ w.S) &&ₒ
  ((w.h ≤ₒ b.hl) ||ₒ (w.h*L ≤ₒ (1-g.B)*w.V)) &&ₒ
  ((w.S ≤ₒ w.C) ||ₒ ((1 ≤ₒ a.K) &&ₒ (0 ≤ₒ b.S-g.f*(13/50)) &&ₒ (z.f*(b.S-g.f*(13/50)) ≤ₒ a.q) &&ₒ
    (sqr (a.t) ≤ₒ (a.K-1)*(z.Y*w.V)) &&ₒ
    (sqr s+2*s*a.t ≤ₒ (a.K+z.Y/(g.U*(1+1/96)))*(g.R*w.V)) &&ₒ
    (0 ≤ₒ a.t) &&ₒ ((a.q*a.K-2*a.t)*w.C+w.j*w.M ≤ₒ sqr (w.C))))

def Fit.read (a : Fit Wire) : Fit ℝ := ⟨a.q.value,a.t.value,a.K.value⟩
def Fit.scale (a : Fit ℕ) : Fit Wire := ⟨unitQ a.q,unitQ a.t,unitQ a.K⟩

theorem Room.sound (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (s L : Wire)
    (w : Piece Wire) (a : Fit Wire) (h : (checkRoom g z b s L w a).claim) :
    Room g.read z.read b.read s.value L.value w.read a.read := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  exact ⟨h0,h1,h2,h3,h4⟩

/-! A block together with the range of the labels and of the variance. -/
structure Slab (i m r : ℕ) (g : Gauge ℝ) (z : Shelf ℝ) (b : View ℝ) (s L : ℝ)
    (M T : Row n) (G : Family n) (H : Row n → ℝ) : Prop where
  d : Block i m r g z b M T G H
  cap : ∀ a, shift m r G H a ≤ s
  room : energy m r G H ≤ L*(1-excess r G H)

section
variable {g : Gauge ℝ} {z : Shelf ℝ} {b : View ℝ} {w : Piece ℝ} {s L : ℝ} {a : Fit ℝ}

theorem Slab.mean (d : Slab i m r g z b s L M T G H) (c : Room g z b s L w a)
    (lo : w.V ≤ energy m r G H) : w.h ≤ Slice.mean (r-1) H := by
  rcases c.h with h|h
  · exact h.trans d.d.hl
  · refine le_of_mul_le_mul_right ?_ c.L0
    apply h.trans
    rw [d.d.q.o.densities.2]
    have a1 := mul_le_mul_of_nonneg_left (lo.trans d.room) d.d.p.amin.le
    have a2 := mul_le_mul_of_nonneg_right (sub_le_sub_left d.d.p.band.both 1)
      (mul_nonneg c.L0.le d.d.u0.le)
    unfold upWeight
    linarith only [a1,a2]

/-! The node data determined by a block and by the recorded cap. -/
def nodes (d : Block i m r g z b M T G H) (C : ℝ) (h : 0 < C) : Data :=
  ⟨1-inclusion m r,energy m r G H,C,sub_pos.mpr (incl_lt d.q.f.hr m),
    sub_lt_self _ d.p.band.l0,d.v,h⟩

theorem Slab.cell (d : Slab i m r g z b s L M T G H) (c : Room g z b s L w a) (t : Area g z b w)
    (o : Signs w) (lo : w.V ≤ energy m r G H) (hi : energy m r G H ≤ w.M) :
    Cell i m r g z b w (nodes d.d w.C t.h2) M T G H := by
  have f := d.d.q.f
  have hr := f.hr
  have i0 := inflation_pos (by omega : 1 ≤ r) f.within
  have lab : ∀ j, Slice.label m r G H j ≤ w.S := by
    intro j
    have e : Slice.label m r G H j = inflation n r*shift m r G H j := by
      unfold shift; field_simp
    rw [e]
    exact ((mul_le_mul_of_nonneg_left (d.cap j) i0.le).trans
      (mul_le_mul_of_nonneg_right (d.d.p.infl f) c.s0)).trans c.S
  have q : Match (nodes d.d w.C t.h2) m r G H := ⟨rfl,rfl⟩
  refine ⟨d.d,t,o,q,rfl,lo,hi,d.mean c lo,lab,?_⟩
  rcases c.cap with h|⟨h1,h2,h3,h4,h5,h6,h7⟩
  · exact support_cap f q (fun j => (lab j).trans h)
  · refine price_cap ((show Marked g z b w.V s a.q a.t a.K from ⟨h6,h1,h2,h3,h4,h5⟩).apply
      d.d o.V lo c.s0 d.cap) ?_
    have j1 : 1-inclusion m r ≤ w.j := (sub_le_sub_left d.d.p.band.low 1).trans t.h10
    have := mul_le_mul j1 hi d.d.v.le o.j
    change (a.q*a.K-2*a.t)*w.C+(1-inclusion m r)*energy m r G H ≤ w.C^2
    linarith only [this,h7]

/-! The rounded inputs cover the node data. -/
theorem Cell.covers {w : Piece ℕ} {p : Data} (c : Cell i m r g z b w.scale.read p M T G H) :
    Table.Covers w.input p := by
  have q := Table.Qr
  have q0 := Table.Qr.ne'
  have co : (Table.Q:ℝ)*p.C = w.C := by
    rw [c.C]; change (Table.Q:ℝ)*((w.C:ℝ)/Table.Q) = _; field_simp
  have pick : ∀ {a : ℕ} {x : ℝ}, (a:ℝ)/Table.Q ≤ x → (a:ℝ) ≤ Table.Q*x := by
    intro a x h
    rwa [div_le_iff₀ q,mul_comm] at h
  refine ⟨pick (c.a.h9.trans c.jlo),?_,?_,?_,pick c.alo,co.ge,?_⟩
  · have := c.jhi
    change _ ≤ (w.j:ℝ)/Table.Q at this
    rwa [le_div_iff₀ q,mul_comm] at this
  · have := c.a.h11
    change (w.j:ℝ)/Table.Q < 1 at this
    rw [div_lt_one q] at this
    exact_mod_cast this
  · have h := c.a.h8
    change (w.u:ℝ)/Table.Q*w.scale.read.M ≤ _ at h
    have u := (mul_le_mul_of_nonneg_left c.vhi (by positivity : (0:ℝ) ≤ (w.u:ℝ)/Table.Q)).trans h
    rw [← c.C] at u
    have cp := p.cp
    change (w.u:ℝ)*p.a ≤ _
    rw [Data.a,← mul_div_assoc,div_le_iff₀ cp]
    rw [div_mul_eq_mul_div,div_le_iff₀ q] at u
    linarith only [u]
  · have := c.a.h3
    change 0 < (w.t:ℝ)/Table.Q at this
    have t := (div_pos_iff_of_pos_right q).mp this
    exact_mod_cast t

theorem Cell.values {w : Piece ℕ} {p : Data} (c : Cell i m r g z b w.scale.read p M T G H)
    (h : w.input.run k = w.output) : Values p k w.scale.read := by
  have a := c.covers
  have o : ∀ {f : Table.Output → ℕ} {x : ℝ}, x ≤ (f (w.input.run k):ℝ)/Table.Q →
      x ≤ (f w.output:ℝ)/Table.Q := by
    intro f x q
    rwa [h] at q
  exact ⟨o (f := Table.Output.P) (Table.price a k),o (f := Table.Output.E) (Table.error a k),
    o (f := Table.Output.l) (Table.slopes a k).1,o (f := Table.Output.r) (Table.slopes a k).2,
    o (f := Table.Output.T) (Table.cubic a k).1,o (f := Table.Output.W) (Table.cubic a k).2⟩
end

/-! One recorded interval. -/
structure Item where
  w : Piece ℕ
  a : Fit ℕ

open scoped Arithmetic in
def testRow (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (s L : Wire) (x : Item) : Bool :=
  decide (x.w.input.run 14 = x.w.output) &&
    (checkArea g z b x.w.scale &&ₒ checkErrors g z b x.w.scale &&ₒ checkClose g z b x.w.scale &&ₒ
      checkRoom g z b s L x.w.scale x.a.scale).code

theorem testRow.sound {g : Gauge Wire} {z : Shelf Wire} {b : View Wire} {s L : Wire} {x : Item}
    (h : testRow g z b s L x = true)
    (d : Slab i m r g.read z.read b.read s.value L.value M T G H)
    (lo : (unitQ x.w.V).value ≤ energy m r G H) (hi : energy m r G H ≤ (unitQ x.w.M).value) :
    False := by
  obtain ⟨t,u⟩ := Bool.and_eq_true_iff.mp h
  have v := (checkArea g z b x.w.scale &&ₒ checkErrors g z b x.w.scale &&ₒ
    checkClose g z b x.w.scale &&ₒ checkRoom g z b s L x.w.scale x.a.scale).sound u
  obtain ⟨p,q,r',l⟩ := v
  have ar := Area.sound _ _ _ _ p
  have c := d.cell (Room.sound _ _ _ _ _ _ _ l) ar (signs x.w) lo hi
  exact c.impossible (c.values (of_decide_eq_true t)) (by norm_num) (Errors.sound _ _ _ _ q)
    (Close.sound _ _ _ _ r')

/-! Consecutive intervals start at or before the end of the previous one. -/
def testRows (g : Gauge Wire) (z : Shelf Wire) (b : View Wire) (s L : Wire) :
    Wire → Wire → List Item → Bool
  | _, _, [] => false
  | V, E, x::xs => (weak (unitQ x.w.V) V).code && (testRow g z b s L x &&
      ((weak E (unitQ x.w.M)).code || testRows g z b s L (unitQ x.w.M) E xs))

theorem testRows.sound {g : Gauge Wire} {z : Shelf Wire} {b : View Wire} {s L E : Wire}
    (d : Slab i m r g.read z.read b.read s.value L.value M T G H)
    (hi : energy m r G H ≤ E.value) : ∀ (l : List Item) (V : Wire),
    testRows g z b s L V E l = true → V.value ≤ energy m r G H → False
  | [], _, h, _ => by simp [testRows] at h
  | x::xs, V, h, lo => by
    simp only [testRows,Bool.and_eq_true,Bool.or_eq_true] at h
    obtain ⟨a,b',c⟩ := h
    have a := (weak _ _).sound a
    rcases le_total (energy m r G H) (unitQ x.w.M).value with u|u
    · exact testRow.sound b' d (le_trans a lo) u
    rcases c with c|c
    · exact testRow.sound b' d (le_trans a lo) (hi.trans ((weak _ _).sound c))
    · exact testRows.sound d hi xs _ c u

#print axioms Slab.cell
#print axioms Cell.values
#print axioms testRow.sound
#print axioms testRows.sound
end Erdos1020.Slice.Traces.Peak.Nodes
