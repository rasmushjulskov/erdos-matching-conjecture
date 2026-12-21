import Erdos1020General.ReduceOrder

/-! Eliminate low-order population and marginal variables from both layers. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

theorem Admissible.g_nil (h : Admissible u z) : u.book.raw .g [] = u.book.g := by
  rw [row_mean,(row_one u).2.1,h.read_g]

theorem Admissible.h_nil (h : Admissible u z) : u.book.raw .h [] = u.book.h := by
  rw [h_raw u [] h.frame.within.le,h.read_h]
  simp [monomial]

theorem Admissible.d_zero (h : Admissible u z) :
    u.book.bin .d 0 0 (.raw []) = 1-u.book.z0 := by
  have t := h.level_range false
  have e := h.no_mark false true []
  have a : (layer (level r false) u.T).Nonempty := powersetCard_nonempty.mpr t.2
  simp only [Setup.siteFn,↓reduceIte,show monomial u.c [] = fun _ => 1 by rfl,
    mul_one,avg_sub,avg_const a] at e
  exact e

theorem Admissible.d_one (h : Admissible u z) :
    u.book.bin .d 1 0 (.raw []) = u.book.t0 := by
  have e := h.read_missed false 0
  simp only [pow_zero,one_mul] at e
  change _ = single r u.M (ind u.G) u.T
  rw [single,one_block]
  exact e

theorem Admissible.h_zero (h : Admissible u z) :
    u.book.bin .h 0 0 (.raw []) = u.book.z1 := by
  have e := h.no_mark true false []
  simp only [show monomial u.c [] = fun _ => 1 by rfl,mul_one] at e
  exact e

theorem Admissible.h_one (h : Admissible u z) :
    u.book.bin .h 1 0 (.raw []) = 1-u.book.t1 := by
  have e := h.one_mark true false 0 []
  have t := (h.level_range true).2
  have a : (layer (level r true - 1) u.T).Nonempty := powersetCard_nonempty.mpr (by omega)
  change _ = 1-single (level r true) u.M u.H u.T
  simp only [show monomial u.c [] = fun _ => 1 by rfl,mul_one,pow_zero] at e
  rw [single,one_block]
  simp only [withMark,avg_sub,avg_const a,avg_const h.frame.nonempty.1,sub_sub_cancel]
  exact e

def Book.cheap (v : Book n m r) : Key → ℝ
  | .power 0 => kap n r*n
  | .power 1 => 0
  | .power 2 => v.energy
  | .top 0 => markScale n m r
  | .moment .g (.raw []) => v.g
  | .moment .h (.raw []) => v.h
  | .moment .h (.field b []) => v.field .w b []
  | .bin .d 0 0 (.raw []) => 1-v.z0
  | .bin .d 1 0 (.raw []) => v.t0
  | .bin .h 0 0 (.raw []) => v.z1
  | .bin .h 1 0 (.raw []) => 1-v.t1
  | k => v.get k

def Book.simplified (v : Book n m r) := v.withKeys v.cheap

theorem Admissible.cheap (h : Admissible u z) (k : Key) :
    u.book.cheap k = u.book.get k := by
  unfold Book.cheap
  split
  · change _ = u.book.S 0
    rw [read_S,mass_zero,card_univ,Fintype.card_fin]
  · change _ = u.book.S 1
    rw [read_S,powMass]
    simp only [pow_one,zero_sum,mul_zero]
  · rfl
  · change _ = u.book.mark 0
    rw [read_mark,mass_zero,h.frame.size,markScale]
  · exact h.g_nil.symm
  · exact h.h_nil.symm
  · rfl
  · exact h.d_zero.symm
  · exact h.d_one.symm
  · exact h.h_zero.symm
  · exact h.h_one.symm
  rfl

theorem Admissible.simplified (h : Admissible u z) : u.book.simplified = u.book :=
  Book.withKeys_eq _ h.cheap

#print axioms Admissible.d_zero
#print axioms Admissible.h_one
#print axioms Admissible.simplified
end Erdos1020.Slice.Traces.Moments
