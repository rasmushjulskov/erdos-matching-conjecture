import Erdos1020General.RuleSplit

/-! Unreduced moment coordinates. The mixed correlation is eliminated by the joint list. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

structure Book (n m r : ℕ) where
  get : Key → ℝ
  kernel : List ℕ → ℕ → ℝ

def Setup.book (u : Setup n m r) : Book n m r :=
  ⟨Key.value u,fun p j => mixed m r u.G u.H (fun Y => u.H Y * monomial u.c p Y)
    (fun i => u.c i^j)⟩

namespace Book
variable (v : Book n m r)

def S (j : ℕ) := v.get (.power j)
def mark (j : ℕ) := v.get (.top j)
def raw (a : Tag) (p : List ℕ) := v.get (.moment a (.raw p))
def field (a : Tag) (b : Charge) (p : List ℕ) := v.get (.moment a (.field b p))
def square (a : Tag) (b d : Charge) := v.get (.moment a (.square b d))
def bin (a : Tag) (i j : ℕ) (s : Sample) := v.get (.bin a i j s)
def e := v.get .e
def energy := v.get .v
def g := upWeight (m+1) r + lowWeight (m+1) r * v.e
def h := upWeight (m+1) r * (1-v.e)
def mu := upWeight m r + (lowWeight m r - lowWeight (m+1) r) * (1-v.e)
def offset := -(lowWeight m r - lowWeight (m+1) r) * (1-v.e) / (rate n r * lowWeight (m+1) r)
def allPower (j : ℕ) := v.S j / kap n r

end Book

theorem read_S (u : Setup n m r) (j : ℕ) :
    u.book.S j = powMass (kap n r) univ u.c j := rfl
theorem read_e (u : Setup n m r) : u.book.e = excess r u.G u.H := rfl
theorem read_energy (u : Setup n m r) : u.book.energy = variance r u.c := rfl

theorem read_raw (u : Setup n m r) (a : Tag) (p : List ℕ) :
    u.book.raw a p = JointAvg r (fun X Y =>
      a.value m r u.G u.H X Y * monomial u.c p (a.choose X Y)) := rfl
theorem read_field (u : Setup n m r) (a : Tag) (b : Charge) (p : List ℕ) :
    u.book.field a b p = JointAvg r (fun X Y =>
      a.value m r u.G u.H X Y * (b.value m r u.G u.H X*monomial u.c p (a.choose X Y))) := rfl
theorem read_square (u : Setup n m r) (a : Tag) (b d : Charge) :
    u.book.square a b d = JointAvg r (fun X Y =>
      a.value m r u.G u.H X Y * (b.value m r u.G u.H X*d.value m r u.G u.H X)) := rfl

theorem read_kernel (u : Setup n m r) (p : List ℕ) (j : ℕ) :
    u.book.kernel p j = mixed m r u.G u.H (fun Y => u.H Y * monomial u.c p Y)
      (fun i => u.c i^j) := rfl

theorem Admissible.read_all (h : Admissible u z) (j : ℕ) :
    u.book.allPower j = power u.c j univ := by
  rw [Book.allPower,read_S,powMass,mul_div_cancel_left₀ _ h.frame.kap_pos.ne']
  rfl

theorem Admissible.read_g (h : Admissible u z) : u.book.g = mean r (ind u.G) :=
  h.line.densities.1.symm
theorem Admissible.read_h (h : Admissible u z) : u.book.h = mean (r-1) u.H :=
  h.line.densities.2.symm
theorem Admissible.read_mu (h : Admissible u z) : u.book.mu = mean r (upperTest m r u.G u.H) := by
  rw [h.line.test_average h.frame.within.le,Book.mu,read_e]
theorem Admissible.read_offset (h : Admissible u z) :
    u.book.offset = avgSlack m r u.G u.H :=
  (h.line.slack_mean h.frame.within.le).symm

theorem h_raw (u : Setup n m r) (p : List ℕ) (hn : r ≤ n) :
    u.book.raw .h p = mean (r-1) (fun Y => u.H Y * monomial u.c p Y) :=
  JointAvg.lower hn (fun Y => u.H Y * monomial u.c p Y)

theorem h_raw' (u : Setup n m r) (p : List ℕ) :
    u.book.raw .h p = JointAvg r (fun _ Y => u.H Y * monomial u.c p Y) := rfl
theorem h_field (u : Setup n m r) (p : List ℕ) :
    u.book.field .h .U p = JointAvg r (fun X Y => u.H Y *
      (slack m r u.G u.H X * monomial u.c p Y)) := rfl
theorem w_field (u : Setup n m r) (p : List ℕ) :
    u.book.field .w .U p = JointAvg r (fun X Y => u.H Y *
      (slack m r u.G u.H X * monomial u.c p X)) := rfl

#print axioms Admissible.read_all
#print axioms Admissible.read_mu
#print axioms Admissible.read_offset
#print axioms h_raw
end Erdos1020.Slice.Traces.Moments
