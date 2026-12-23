import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Basic

/-! The quadratic form in one positive degree. It is written once for any
coefficients, linear forms and quadratic forms, so that the analytic proof and
the kernel computation use the same expression. -/

namespace Erdos1020.Tri

/-- Weights of the certificate. -/
structure Wt (A : Type) where
  (fgg fgh fhh kgg kgh khh same spare : A)
  (a1 a2 a3 a4 : A)
  (b1 b2 b3 b4 b5 b6 : A)
  (c1 c2 c3 c4 : A)
  (wggg wggh wghg wghh whgg whgh whhg whhh : A)
  (q1 q2 q3 I J : A)

/-- Scalars of one degree. -/
structure Sc (A : Type) where
  (one half D R bt sig bq bs mm mu xi kap kh s1 s2 s3 : A)

/-- Six coordinates and four free residual directions. -/
structure Co (V : Type) where
  (g h p q s k : V)
  (u1 u2 u3 u4 : V)

section
variable {A V Q : Type} [Add A] [Mul A] [Neg A] [Add V] [SMul A V] [Add Q] (pr : A → V → V → Q)
  (w : Wt A) (c : Sc A) (y : Co V)

def fSingle : Q :=
  pr (w.fgg + w.kgg * c.R + w.same * c.sig + w.spare * ((c.D + c.D + -c.one) * c.R)) y.g y.g +
  pr (w.fgh * c.D + w.kgh * (c.D * c.R) + -(w.I * c.D) + -(w.J * c.kh)) y.g y.h +
  pr (w.fhh * c.D + w.khh * (c.D * c.D * c.R)) y.h y.h

def fPair : Q :=
  (pr (w.wggg * c.R) y.p y.g + pr (-w.wggg) y.p y.p) +
  (pr (w.wggh * (c.D * c.R)) y.p y.h + pr (-w.wggh) y.p y.q) +
  (pr (w.wghg * c.R) y.q y.g + pr (-w.wghg) y.q y.p) +
  (pr (w.wghh * (c.D * c.R)) y.q y.h + pr (-w.wghh) y.q y.q) +
  (pr (w.whgg * (c.D * c.R)) y.s y.g + pr (-(w.whgg * c.D)) y.s y.s) +
  (pr (w.whgh * (c.D * c.D * c.R)) y.s y.h + pr (-(w.whgh * c.D)) y.s y.k) +
  (pr (w.whhg * (c.D * c.R)) y.k y.g + pr (-(w.whhg * c.D)) y.k y.s) +
  (pr (w.whhh * (c.D * c.D * c.R)) y.k y.h + pr (-(w.whhh * c.D)) y.k y.k)

/-- Free directions on the three pairs. -/
def dGG : V := w.a3 • y.h + w.a4 • y.g
def dGH : V := (w.b4 * c.D + -(w.J * c.kap)) • y.h + w.b6 • y.g
def mGH : V := (c.bt * w.b5 + -(c.D * w.I)) • y.g
def dHH : V := (w.c2 * c.D) • y.h + w.c4 • y.g
def mHH : V := (c.half * (c.bt * w.c3 + -(c.D * w.I))) • y.g

def fGG : Q :=
  pr c.one (w.a1 • y.g + (w.a2 * c.D) • y.h) y.p + pr (-(c.one + c.one)) y.u1 y.p +
  (pr (-(c.s1 * (c.one + c.one + (c.R + c.R)))) y.u1 y.u1 +
   pr (-(c.s1 * (c.D * c.R + c.D * c.R + (c.D * c.R + c.D * c.R)))) y.u1 (dGG w y) +
   pr (-(c.s1 * c.D)) (dGG w y) (dGG w y))

def fGH : Q :=
  pr c.one (w.b1 • y.g + (w.b2 * c.D + w.J * c.kap) • y.h) y.q +
  pr c.D (w.b3 • y.h + (w.b5 + w.I) • y.g) y.s +
  pr (-c.one) y.u2 y.q + pr (-c.D) y.u3 y.s +
  (pr (-c.s2) y.u2 y.u2 + pr (-(c.s2 * c.D)) y.u3 y.u3 + pr (-(c.s2 * c.bq)) (mGH w c y) (mGH w c y) +
   pr (-c.s2) (dGH w c y) (dGH w c y) + pr (-(c.s2 * (c.D * c.R + c.D * c.R))) y.u2 y.u3 +
   pr (-(c.s2 * (c.R + c.R))) y.u2 (mGH w c y) + pr (-(c.s2 * (c.R + c.R))) y.u2 (dGH w c y) +
   pr (-(c.s2 * (c.D * c.R + c.D * c.R))) y.u3 (dGH w c y) +
   pr (c.s2 * (c.R + c.R)) (mGH w c y) (dGH w c y))

def fHH : Q :=
  pr c.D (w.c1 • y.h + (w.c3 + w.I) • y.g) y.k + pr (-(c.D + c.D)) y.u4 y.k +
  (pr (-(c.s3 * (c.D + c.D + (c.D * c.D * c.R + c.D * c.D * c.R)))) y.u4 y.u4 +
   pr (-(c.s3 * (c.D * c.R + c.D * c.R + (c.D * c.R + c.D * c.R)))) y.u4 (mHH w c y) +
   pr (-(c.s3 * (c.D * c.R + c.D * c.R + (c.D * c.R + c.D * c.R)))) y.u4 (dHH w c y) +
   pr (-(c.s3 * (c.bs + c.bs + (c.R * c.mm + c.R * c.mm)))) (mHH w c y) (mHH w c y) +
   pr (c.s3 * (c.R * c.mu + c.R * c.mu + (c.R * c.mu + c.R * c.mu))) (mHH w c y) (dHH w c y) +
   pr (-(c.s3 * c.xi)) (dHH w c y) (dHH w c y))

def form : Q := fSingle pr w c y + fPair pr w c y + fGG pr w c y + fGH pr w c y + fHH pr w c y
end

/-- Means of the products of indicators that enter the certificate. -/
structure Mom where
  (g h gg gh hh same spare : ℝ)
  (a2 a3 a4 b2 b4 b5 b6 c2 c3 c4 : ℝ)

/-- The part of the certificate from the means alone. -/
def cst (w : Wt ℝ) (m : Mom) : ℝ :=
  w.fgg * (m.g * m.g - m.g) + w.fgh * (m.g * m.h - m.h) + w.fhh * (m.h * m.h - m.h) +
  w.kgg * (m.g * m.g - m.gg) + w.kgh * (m.g * m.h - m.gh) + w.khh * (m.h * m.h - m.hh) +
  w.same * (m.g * m.g - m.same) + w.spare * (m.g * m.g - m.spare) +
  (w.a1 * (m.gg * m.g - m.gg) + w.a2 * (m.gg * m.h - m.a2) + w.a3 * (m.gg * m.h - m.a3) +
    w.a4 * (m.gg * m.g - m.a4)) +
  (w.b1 * (m.gh * m.g - m.gh) + w.b2 * (m.gh * m.h - m.b2) + w.b3 * (m.gh * m.h - m.gh) +
    w.b4 * (m.gh * m.h - m.b4) + w.b5 * (m.gh * m.g - m.b5) + w.b6 * (m.gh * m.g - m.b6)) +
  (w.c1 * (m.hh * m.h - m.hh) + w.c2 * (m.hh * m.h - m.c2) + w.c3 * (m.hh * m.g - m.c3) +
    w.c4 * (m.hh * m.g - m.c4)) +
  (w.wggg * (m.gg * m.g - m.gg * m.gg) + w.wggh * (m.gg * m.h - m.gg * m.gh) +
   w.wghg * (m.gh * m.g - m.gh * m.gg) + w.wghh * (m.gh * m.h - m.gh * m.gh) +
   w.whgg * (m.gh * m.g - m.gh * m.gh) + w.whgh * (m.gh * m.h - m.gh * m.hh) +
   w.whhg * (m.hh * m.g - m.hh * m.gh) + w.whhh * (m.hh * m.h - m.hh * m.hh)) +
  (w.q1 * (m.gg * m.gg - m.gg) + w.q2 * (m.gh * m.gh - m.gh) + w.q3 * (m.hh * m.hh - m.hh))
end Erdos1020.Tri
