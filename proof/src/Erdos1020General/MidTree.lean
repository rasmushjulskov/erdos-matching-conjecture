import Erdos1020General.MidMixed

/-! A checked binary subdivision. A leaf either refutes the constraints or
shows that the variance would exceed its ceiling. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Outer.Test.Mid
open Moments
open Pencil.Calc
variable {κ n m r : ℕ} {M T X : Row n} {G : Family n} {H : Row n → ℝ}

inductive Tree where
  | leaf (e : Entry)
  | dead (w : Rates ℕ) (f : List (Step ℕ))
  | mass (cut : ℕ) (left right : Tree)
  | share (cut : ℕ) (left right : Tree)
  | variance (cut : ℕ) (left right : Tree)

section
open scoped Arithmetic

def checkRates (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (w : Rates Wire) : Check :=
  checkSigns κ b w &&ₒ checkInitial κ d b w &&ₒ
    ((0 <ₒ b.hi &&ₒ b.hi ≤ₒ w.roof) ||ₒ w.cost ≤ₒ d.om*sqr w.q*d.R*w.roof)

def closing (y : Root Wire) (q : Quota Wire) (u g : Wire) : Check := q.nu ≤ₒ u &&ₒ y.gamma ≤ₒ g
def beyond (w : Rates Wire) (u _g : Wire) : Check := w.roof <ₒ u

def testLeaf (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (e : Entry) : Bool :=
  let w := e.w.map rounded
  let y := rootMap rounded e.y
  let q := quotaMap rounded e.q
  (checkRates κ d b w).code && route κ d b w (closing y q) b.lo 0 e.f &&
    (checkProper q &&ₒ checkRoots κ d b w y q &&ₒ checkFinal κ d b w y q).code &&
    pieces q (window d b w y) 0 e.zs

def testDead (κ : ℕ) (d : Rank Wire) (b : Slab Wire) (w : Rates ℕ) (f : List (Step ℕ)) : Bool :=
  (checkRates κ d b (w.map rounded)).code &&
    route κ d b (w.map rounded) (beyond (w.map rounded)) b.lo 0 f

def verify (κ : ℕ) (d : Rank Wire) (b : Slab Wire) : Tree → Bool
  | .leaf e => testLeaf κ d b e
  | .dead w f => testDead κ d b w f
  | .mass c l r => verify κ d {b with W := rounded c} l && verify κ d {b with L := rounded c} r
  | .share c l r => verify κ d {b with S := rounded c} l && verify κ d {b with s := rounded c} r
  | .variance c l r => (strict 0 (rounded c)).code &&
      verify κ d {b with hi := rounded c} l && verify κ d {b with lo := rounded c} r
end

variable {i l : ℕ} {d : Rank Wire} {b : Slab Wire} {v : Report} {a : Experiment l n}

theorem boxed {w : Rates Wire} (z : Span κ i m r d.read) (h : From48.Budget m r v)
    (f : Fits b.read v) (e : (checkRates κ d b w).code = true) :
    Boxed κ i m r d.read b.read w.read v := by
  obtain ⟨x,y,_⟩ := (checkRates κ d b w).sound e
  exact ⟨z,Signs.sound _ _ _ x,Initial.sound _ _ _ _ y,h,f⟩

theorem rates_ok {w : Rates Wire} (z : Span κ i m r d.read) (h : From48.Budget m r v)
    (k : Observed m r v a) (f : Fits b.read v) (t : RangeAt b.read r v (a.V r))
    (e : (checkRates κ d b w).code = true) :
    Boxed κ i m r d.read b.read w.read v ∧ a.V r ≤ w.read.roof*(R r*v.w) := by
  have p := boxed z h f e
  exact ⟨p,p.ceiling k t ((checkRates κ d b w).sound e).2.2⟩

theorem leaf_false {e : Entry} (z : Span κ i m r d.read) (h : From48.Budget m r v)
    (k : Observed m r v a) (sh : Sharp m r v a) (f : Fits b.read v)
    (t : RangeAt b.read r v (a.V r)) (x : testLeaf κ d b e = true) : False := by
  simp only [testLeaf,Bool.and_eq_true] at x
  obtain ⟨⟨⟨x0,x1⟩,x2⟩,x3⟩ := x
  obtain ⟨p,top⟩ := rates_ok z h k f t x0
  obtain ⟨u,g,st,c1,c2⟩ := follow p k sh top x1 ⟨t.1,Or.inl rfl⟩
  obtain ⟨y0,y1,y2⟩ := Check.sound _ x2
  have pr : Prepared κ d.read b.read (e.w.map rounded).read (rootRead (rootMap rounded e.y))
      (values (quotaMap rounded e.q)) := ⟨proper y0,Roots.sound y1,Final.sound y2⟩
  have gam : (rootRead (rootMap rounded e.y)).gamma ≤ g.value := c2
  have co : (rootRead (rootMap rounded e.y)).gamma*v.u ≤ a.Y := by
    rcases st.Y with j|⟨_,j⟩
    · exact (pr.u.gamma.not_ge (gam.trans j.le)).elim
    · exact (mul_le_mul_of_nonneg_right gam p.U.le).trans j
  have ld : Loaded κ i m r d.read b.read (e.w.map rounded).read v a
      (values (quotaMap rounded e.q)) (rootRead (rootMap rounded e.y)) :=
    ⟨p,pr,k,top,(mul_le_mul_of_nonneg_right c1 p.nw.le).trans st.V,co⟩
  exact ld.exclude fun x h c =>
    pieces_ok (b := window d b (e.w.map rounded) (rootMap rounded e.y))
      (l := Arithmetic.number 0) pr.h pr.k.cap c le_rfl c.pos p.t.last x3

theorem dead_false {w : Rates ℕ} {f : List (Step ℕ)} (z : Span κ i m r d.read)
    (h : From48.Budget m r v) (k : Observed m r v a) (sh : Sharp m r v a) (g : Fits b.read v)
    (t : RangeAt b.read r v (a.V r)) (x : testDead κ d b w f = true) : False := by
  rw [testDead,Bool.and_eq_true] at x
  obtain ⟨p,top⟩ := rates_ok z h k g t x.1
  obtain ⟨u,y,st,c⟩ := follow p k sh top x.2 ⟨t.1,Or.inl rfl⟩
  have c' : (w.map rounded).read.roof < u.value := c
  exact (mul_lt_mul_of_pos_right c' p.nw).not_ge (st.V.trans top)

theorem tree_false {t : Tree} (z : Span κ i m r d.read) (h : From48.Budget m r v)
    (k : Observed m r v a) (sh : Sharp m r v a) (f : Fits b.read v)
    (c : RangeAt b.read r v (a.V r)) (x : verify κ d b t = true) : False := by
  induction t generalizing b with
  | leaf e => exact leaf_false z h k sh f c x
  | dead w g => exact dead_false z h k sh f c x
  | mass y l u il iu =>
    rw [verify,Bool.and_eq_true] at x
    rcases le_total v.w (rounded y).value with j|j
    · exact il (b := {b with W := rounded y}) ⟨f.1,j,f.2.2⟩ c x.1
    · exact iu (b := {b with L := rounded y}) ⟨j,f.2⟩ c x.2
  | share y l u il iu =>
    rw [verify,Bool.and_eq_true] at x
    rcases le_total v.s (rounded y).value with j|j
    · exact il (b := {b with S := rounded y}) ⟨f.1,f.2.1,f.2.2.1,j⟩ c x.1
    · exact iu (b := {b with s := rounded y}) ⟨f.1,f.2.1,j,f.2.2.2⟩ c x.2
  | variance y l u il iu =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at x
    rcases le_total (a.V r) ((rounded y).value*(R r*v.w)) with j|j
    · exact il (b := {b with hi := rounded y}) f ⟨c.1,Or.inr j⟩ x.1.2
    · exact iu (b := {b with lo := rounded y}) f ⟨j,c.2⟩ x.2

/-- The normalizing price is positive before any experiment is chosen. -/
theorem tree_pos {t : Tree} {V : ℝ} (z : Span κ i m r d.read) (h : From48.Budget m r v)
    (f : Fits b.read v) (c : RangeAt b.read r v V) (x : verify κ d b t = true) : 0 < v.Q := by
  induction t generalizing b with
  | leaf e =>
    simp only [verify,testLeaf,Bool.and_eq_true] at x
    exact (boxed z h f x.1.1.1).Q
  | dead w g =>
    rw [verify,testDead,Bool.and_eq_true] at x
    exact (boxed z h f x.1).Q
  | mass y l u il iu =>
    rw [verify,Bool.and_eq_true] at x
    rcases le_total v.w (rounded y).value with j|j
    · exact il (b := {b with W := rounded y}) ⟨f.1,j,f.2.2⟩ c x.1
    · exact iu (b := {b with L := rounded y}) ⟨j,f.2⟩ c x.2
  | share y l u il iu =>
    rw [verify,Bool.and_eq_true] at x
    rcases le_total v.s (rounded y).value with j|j
    · exact il (b := {b with S := rounded y}) ⟨f.1,f.2.1,f.2.2.1,j⟩ c x.1
    · exact iu (b := {b with s := rounded y}) ⟨f.1,f.2.1,j,f.2.2.2⟩ c x.2
  | variance y l u il iu =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at x
    rcases le_total V ((rounded y).value*(R r*v.w)) with j|j
    · exact il (b := {b with hi := rounded y}) f ⟨c.1,Or.inr j⟩ x.1.2
    · exact iu (b := {b with lo := rounded y}) f ⟨j,c.2⟩ x.2

#print axioms rates_ok
#print axioms leaf_false
#print axioms dead_false
#print axioms tree_false
#print axioms tree_pos
end Erdos1020.Slice.Traces.Outer.Test.Mid
