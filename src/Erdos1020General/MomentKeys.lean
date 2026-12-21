import Erdos1020General.SizeRoots

/-! Semantic dictionary for the variables in a moment certificate. The
joint number attached to a variable is independent of every dual weight. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains

structure Setup (n m r : ℕ) where
  G : Family n
  H : Row n → ℝ
  M : Row n
  T : Row n
  last : Fin n
  next : Fin n
  refusal : ℝ

def Setup.c (u : Setup n m r) := label m r u.G u.H

structure Meets (u : Setup n m r) (z : Region) : Prop where
  frame : Frame m r u.M u.T
  line : OnLine (m+1) r u.G u.H
  last : Last u.M u.last
  next : First u.T u.next
  range : 0 ≤ u.refusal ∧ u.refusal ≤ 1
  limits : Limits r u.c (values (m+1) r z).cap (values (m+1) r z).variance

inductive Sample where
  | raw (l : List ℕ)
  | field (c : Charge) (l : List ℕ)
  | square (c b : Charge)
  deriving DecidableEq, Repr

def Sample.valid : Sample → Prop
  | .raw l => (∀ j ∈ l, 1 ≤ j) ∧ l.sum ≤ 8
  | .field _ l => (∀ j ∈ l, 1 ≤ j) ∧ l.sum ≤ 4
  | .square _ _ => True

instance (s : Sample) : Decidable s.valid := by
  cases s <;> unfold Sample.valid <;> infer_instance

def Sample.mean (u : Setup n m r) (w : Row n → Row n → ℝ) (tag : Tag) : Sample → ℝ
  | .raw l => localMoment r w tag u.c l
  | .field b l => pricedMoment m r u.G u.H w tag u.c l b
  | .square b a => pairedMoment m r u.G u.H w b a

def Sample.cost (q : Draw.Data) : Sample → ℚ
  | .raw l => entries q.m l.sum
  | .field _ l => 2 * root q l.sum
  | .square _ _ => 4

inductive Key where
  | e | v | h1 | anchor | sep | z | z0 | z1 | t0 | t1 | p0 | p1 | rmean
  | top (j : ℕ)
  | power (j : ℕ)
  | moment (tag : Tag) (s : Sample)
  | bin (tag : Tag) (d j : ℕ) (s : Sample)
  | first (i j : Fin 12)
  | move (i j : Fin 12)
  deriving DecidableEq, Repr

def Key.valid : Key → Prop
  | .power j => 2 ≤ j
  | .moment _ s => s.valid
  | .bin _ d _ s => d ≤ 1 ∧ s.valid
  | _ => True

instance (k : Key) : Decidable k.valid := by
  cases k <;> unfold Key.valid <;> infer_instance

def Key.value (u : Setup n m r) : Key → ℝ
  | .e => excess r u.G u.H
  | .v => variance r u.c
  | .h1 => linearGram r (nested (r-1) u.H) (nested (r-1) u.H)
  | .anchor => Traces.anchor r u.M u.H
  | .sep => u.c u.last
  | .z => u.c u.next
  | .z0 => avg (layer r u.T) (ind u.G)
  | .z1 => avg (layer (r-1) u.T) u.H
  | .t0 => single r u.M (ind u.G) u.T
  | .t1 => single (r-1) u.M u.H u.T
  | .p0 => lastCost r u.last (ind u.G) u.T
  | .p1 => lastCost (r-1) u.last u.H u.T
  | .rmean => u.refusal
  | .top j => powMass (kap n r) u.M u.c j
  | .power j => powMass (kap n r) univ u.c j
  | .moment tag s => s.mean u (tag.value m r u.G u.H) tag
  | .bin tag d j s => s.mean u (binWeight tag m r u.G u.H u.M u.T u.c d j) tag
  | .first i j => linearGram r (jointRows m r u.G u.H i) (jointRows m r u.G u.H j)
  | .move i j => ip r (D r (jointRows m r u.G u.H i)) (jointRows m r u.G u.H j)

def Key.cost (q : Draw.Data) : Key → ℚ
  | .v => q.variance
  | .sep | .z => q.cap
  | .top j => q.cap^j
  | .power j => q.cap^(j-2)*q.variance
  | .moment _ s => s.cost q
  | .bin _ _ j s => 4*q.cap^j*s.cost q
  | .first i j | .move i j => root q (degree i)*root q (degree j)
  | _ => 1

#print axioms Sample.mean
#print axioms Key.value
#print axioms Key.cost
end Erdos1020.Slice.Traces.Moments
