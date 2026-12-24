import Erdos1020General.MidVerdict

/-! Cover the lower singleton probability by intervals. On each of them cover the ratio by slices. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc

/-- No values satisfy the constraints at these probabilities. -/
def Refuted (q : Quota ℝ) (P g : ℝ) := ∀ w, ¬Possible q P g w

def Offers (q : Quota ℝ) (b : Window ℝ) (x h : ℝ) :=
  ∃ P g : ℝ, x ≤ P ∧ b.eta+q.f*h ≤ g ∧ 0 ≤ P ∧ 0 ≤ g ∧ g ≤ 1 ∧ Refuted q P g

section
open scoped Arithmetic

def priceEnd (b : Window Wire) (l P : Wire) : Check :=
  b.S ≤ₒ (1-b.E)*P+b.E*l/(b.W*b.I) &&ₒ b.S ≤ₒ (1-b.F)*P+b.F*l/(b.W*b.I)

def prices (b : Window Wire) (l : Wire) (z : Slot Wire) : Check :=
  let a := 1-b.F+b.R*b.F/b.I
  (0 <ₒ a &&ₒ b.S ≤ₒ a*z.P0 &&ₒ b.S ≤ₒ a*z.P1) ||ₒ
   (b.E <ₒ 1 &&ₒ b.F <ₒ 1 &&ₒ priceEnd b l z.P0 &&ₒ priceEnd b z.hi z.P1)

def checkSite (q : Quota Wire) (P0 P1 g0 g1 : Wire) : Check :=
  let k := q.eps+q.lam*P0
  let r := 2*(1-g1)-q.f*g1
  0 <ₒ P1 &&ₒ P1 ≤ₒ P0 &&ₒ 0 ≤ₒ g0 &&ₒ g1 <ₒ 1 &&ₒ 0 <ₒ r &&ₒ
    (k ≤ₒ q.d0 ||ₒ sqr k*q.f <ₒ 4*q.nu*P1*r)

def cover (q : Quota Wire) (P0 P1 g0 g1 : Wire) (t0 : Wire) : List (Bool × Strip ℕ) → Bool
  | [] => (2*(1-g0) ≤ₒ q.f*t0).code
  | (b,c)::cs => (t0 <ₒ (c.map fine).t1).code && testSlice q P0 P1 g0 g1 t0 (b,c.map fine) &&
      cover q P0 P1 g0 g1 (c.map fine).t1 cs

def level (q : Quota Wire) (b : Window Wire) (l : Wire) : Wire := b.eta+q.f*l

def testPiece (q : Quota Wire) (b : Window Wire) (l : Wire) (p : Piece) : Bool :=
  let z := p.z.map rounded
  (l <ₒ z.hi).code && (prices b l z).code &&
    (checkSite q z.P0 z.P1 (level q b l) (level q b z.hi)).code &&
    cover q z.P0 z.P1 (level q b l) (level q b z.hi) 0 p.chord

def pieces (q : Quota Wire) (b : Window Wire) (l : Wire) : List Piece → Bool
  | [] => (b.last ≤ₒ l).code
  | p::ps => testPiece q b l p && pieces q b (p.z.map rounded).hi ps
end

variable {q : Quota Wire} {b : Window Wire} {P0 P1 g0 g1 t0 l : Wire} {x h s : ℝ}

theorem site_ok (d : Proper (values q)) (t : (checkSite q P0 P1 g0 g1).claim)
    (mono : g0.value ≤ g1.value) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    Site (values q) (line P0.value P1.value s) (line g0.value g1.value s) := by
  obtain ⟨a,b,_,c,r,k⟩ := t
  change 0 < P1.value at a
  change P1.value ≤ P0.value at b
  change g1.value < 1 at c
  change 0 < 2*(1-g1.value)-(values q).f*g1.value at r
  change (values q).eps+(values q).lam*P0.value ≤ (values q).d0 ∨
    ((values q).eps+(values q).lam*P0.value)^2*(values q).f <
      4*(values q).nu*P1.value*(2*(1-g1.value)-(values q).f*g1.value) at k
  have p := line_ge s0 s1 b le_rfl
  have p' := line_le s0 s1 le_rfl b
  have e := line_le s0 s1 mono le_rfl
  have lam := d.Z.trans_le d.lam
  have side : 2*(1-g1.value)-(values q).f*g1.value ≤
      2*(1-line g0.value g1.value s)-(values q).f*line g0.value g1.value s := by
    linarith only [e,mul_le_mul_of_nonneg_left e d.f.le]
  have K : EndTest.K (values q) (line P0.value P1.value s) ≤
      (values q).eps+(values q).lam*P0.value := by
    unfold EndTest.K
    linarith only [mul_le_mul_of_nonneg_left p' lam.le]
  refine ⟨a.trans_le p,sub_pos.mpr (e.trans_lt c),r.trans_le side,?_⟩
  rcases k with k|k
  · exact Or.inl (K.trans k)
  right
  have K0 : 0 ≤ EndTest.K (values q) (line P0.value P1.value s) :=
    add_nonneg d.eps (mul_nonneg lam.le (a.trans_le p).le)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ K0 K 2) d.f.le).trans_lt (k.trans_le ?_)
  have nu := d.nu
  exact mul_le_mul (mul_le_mul_of_nonneg_left p (by positivity)) side r.le
    (mul_nonneg (by positivity) (a.trans_le p).le)

theorem cover_ok (d : Proper (values q)) (pc : 0 < (values q).cap) {w : Values}
    {cs : List (Bool × Strip ℕ)} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (e : Site (values q) (line P0.value P1.value s) (line g0.value g1.value s))
    (p : Possible (values q) (line P0.value P1.value s) (line g0.value g1.value s) w)
    (mono : g0.value ≤ g1.value) (n : 0 ≤ t0.value) (l : t0.value*w.T < w.z)
    (t : cover q P0 P1 g0 g1 t0 cs = true) : False := by
  induction cs generalizing t0 with
  | nil =>
    have a : 2*(1-g0.value) ≤ (values q).f*t0.value := (weak _ _).sound t
    have b := half_label d e p
    have c := mul_le_mul_of_nonneg_right a p.T.le
    have g := mul_le_mul_of_nonneg_right (line_ge s0 s1 le_rfl mono) p.T.le
    linarith only [b,c,g,mul_lt_mul_of_pos_left l d.f]
  | cons c cs ih =>
    obtain ⟨b,c⟩ := c
    rw [cover,Bool.and_eq_true,Bool.and_eq_true] at t
    obtain ⟨⟨t1,t2⟩,t3⟩ := t
    have up : t0.value < (c.map fine).t1.value := (strict _ _).sound t1
    rcases le_or_gt w.z ((c.map fine).t1.value*w.T) with r|r
    · obtain ⟨x,y,z⟩ := tested t2
      exact slice_refutes d pc z s0 s1 e p l r n
    · exact ih (n.trans up.le) r t3

theorem prices_ok {z : Slot Wire} (t : Fees (limits b) x h) (n : 0 ≤ l.value)
    (lo : l.value ≤ h) (hi : h ≤ z.hi.value) (lt : l.value < z.hi.value)
    (e : (prices b l z).claim) :
    x ≤ line z.P0.value z.P1.value ((h-l.value)/(z.hi.value-l.value)) := by
  have u := sub_pos.mpr lt
  let s := (h-l.value)/(z.hi.value-l.value)
  have s0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr lo) u.le
  have s1 : s ≤ 1 := (div_le_one u).mpr (sub_le_sub_right hi _)
  have eq : h = line l.value z.hi.value s := by
    unfold line s
    rw [mul_div_cancel₀ _ u.ne']
    ring
  change x ≤ line z.P0.value z.P1.value s
  let v := limits b
  have both (a c : ℝ) (pos : 0 < a) (i : v.S ≤ a*z.P0.value+c*l.value/(v.W*v.I))
      (j : v.S ≤ a*z.P1.value+c*z.hi.value/(v.W*v.I))
      (k : a*x+c*h/(v.W*v.I) ≤ v.S) : x ≤ line z.P0.value z.P1.value s := by
    have y := line_ge s0 s1 i j
    have f : line (a*z.P0.value+c*l.value/(v.W*v.I)) (a*z.P1.value+c*z.hi.value/(v.W*v.I)) s =
        a*line z.P0.value z.P1.value s+c*h/(v.W*v.I) := by
      rw [eq]
      unfold line
      ring
    rw [f] at y
    exact le_of_mul_le_mul_left (le_of_add_le_add_right (k.trans y)) pos
  rcases e with ⟨a,i,j⟩|⟨a,c,⟨i0,i1⟩,j0,j1⟩
  · have y := line_ge s0 s1 i j
    have a' : 0 < 1-v.F+v.R*v.F/v.I := a
    have f : line ((1-v.F+v.R*v.F/v.I)*z.P0.value) ((1-v.F+v.R*v.F/v.I)*z.P1.value) s =
        (1-v.F+v.R*v.F/v.I)*line z.P0.value z.P1.value s := by
      unfold line
      ring
    exact le_of_mul_le_mul_left ((t.cost.trans y).trans_eq f) a'
  rcases t.pair h (n.trans lo) le_rfl with k|k
  · exact both (1-v.E) v.E (sub_pos.mpr a) i0 j0 k
  · exact both (1-v.F) v.F (sub_pos.mpr c) i1 j1 k

theorem piece_ok {p : Piece} (d : Proper (values q)) (pc : 0 < (values q).cap)
    (t : Fees (limits b) x h) (n : 0 ≤ l.value) (lo : l.value ≤ h)
    (hi : h ≤ (p.z.map rounded).hi.value) (e : testPiece q b l p = true) :
    Offers (values q) (limits b) x h := by
  simp only [testPiece,Bool.and_eq_true] at e
  obtain ⟨⟨⟨a,c⟩,f⟩,k⟩ := e
  have lt : l.value < (p.z.map rounded).hi.value := (strict _ _).sound a
  have pr := prices_ok t n lo hi lt ((prices _ _ _).sound c)
  have st := (checkSite _ _ _ _ _).sound f
  have u := sub_pos.mpr lt
  let s := (h-l.value)/((p.z.map rounded).hi.value-l.value)
  have s0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr lo) u.le
  have s1 : s ≤ 1 := (div_le_one u).mpr (sub_le_sub_right hi _)
  have mono : (level q b l).value ≤ (level q b (p.z.map rounded).hi).value :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left lt.le d.f.le)
  have site := site_ok d st mono s0 s1
  have g0 : 0 ≤ (level q b l).value := st.2.2.1
  have eq : (limits b).eta+(values q).f*h =
      line (level q b l).value (level q b (p.z.map rounded).hi).value s := by
    change _ = line ((limits b).eta+(values q).f*l.value)
      ((limits b).eta+(values q).f*(p.z.map rounded).hi.value) s
    unfold line s
    field_simp
    ring
  refine ⟨_,_,pr,eq.le,site.pos.le,g0.trans (line_ge s0 s1 le_rfl mono),
    (sub_pos.mp site.sign).le,fun w y => ?_⟩
  exact cover_ok (t0 := Arithmetic.number 0) d pc s0 s1 site y mono le_rfl
    (by change 0*w.T < w.z; rw [zero_mul]; exact y.z) k

theorem pieces_ok {ps : List Piece} (d : Proper (values q)) (pc : 0 < (values q).cap)
    (t : Fees (limits b) x h) (n : 0 ≤ l.value) (lo : l.value ≤ h)
    (start : l.value < b.last.value) (e : pieces q b l ps = true) :
    Offers (values q) (limits b) x h := by
  induction ps generalizing l with
  | nil => exact (start.not_ge ((weak _ _).sound e)).elim
  | cons p ps ih =>
    rw [pieces,Bool.and_eq_true] at e
    rcases le_or_gt h (p.z.map rounded).hi.value with w|w
    · exact piece_ok d pc t n lo w e.1
    · have a := e.1
      simp only [testPiece,Bool.and_eq_true] at a
      have up : l.value < (p.z.map rounded).hi.value := (strict _ _).sound a.1.1.1
      exact ih (n.trans up.le) w.le (w.trans_le t.last) e.2

#print axioms site_ok
#print axioms cover_ok
#print axioms prices_ok
#print axioms pieces_ok
end Erdos1020.Slice.Traces.Outer.Test.Mid
