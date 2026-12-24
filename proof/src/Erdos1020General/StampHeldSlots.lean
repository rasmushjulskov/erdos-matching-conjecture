import Erdos1020General.StampIntake

/-! Collect signs by their original slot numbers, in any order. The bits of one
number say which slots are held. Every bit needs its proof. A cut of the list
enters only through `resume`, so it never changes a finished join. -/
namespace Erdos1020.Stamp.Dispatch.Collect
variable {l : Atlas.Layouts} {q : Queue} {xs want : List ℕ} {a b bits : ℕ}

def Held (l : Atlas.Layouts) (q : Queue) (bits : ℕ) : Prop :=
  ∀ i, bits.testBit i = true → Sign l q i

def mask (xs : List ℕ) : ℕ := xs.foldr (fun i m => 2^i ||| m) 0

theorem mem_of_mask {i : ℕ} : ∀ {xs : List ℕ}, (mask xs).testBit i = true → i ∈ xs
  | [], h => by simp [mask] at h
  | x :: xs, h => by
    change (2^x ||| mask xs).testBit i = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact List.mem_cons.mpr (.inl (of_decide_eq_true h).symm)
    · exact List.mem_cons_of_mem _ (mem_of_mask h)

theorem Held.of_list (s : Signed l q xs) (e : mask xs = bits) : Held l q bits := by
  subst e
  intro i h m r hm hr v
  exact s i (mem_of_mask h) hm hr v

theorem Held.join (s : Held l q a) (t : Held l q b) : Held l q (a ||| b) := by
  intro i h m r hm hr v
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact s i h hm hr v
  · exact t i h hm hr v

theorem Held.cast (s : Held l q a) (e : a = b) : Held l q b := e ▸ s

/-- The wanted slots without a held proof. -/
def rest (want : List ℕ) (bits : ℕ) : List ℕ := want.filter (fun i => !(bits.testBit i))

theorem Held.resume (s : Held l q bits) (t : Signed l q (rest want bits)) : Signed l q want := by
  intro i hi m r hm hr v
  by_cases h : bits.testBit i = true
  · exact s i h hm hr v
  · exact t i (List.mem_filter.mpr ⟨hi, by simp [h]⟩) hm hr v

theorem nothing (e : (rest want bits).length = 0) : Signed l q (rest want bits) := by
  intro i hi
  rw [List.length_eq_zero_iff.mp e] at hi
  exact absurd hi List.not_mem_nil

#print axioms mem_of_mask
#print axioms Held.of_list
#print axioms Held.join
#print axioms Held.resume
#print axioms nothing
end Erdos1020.Stamp.Dispatch.Collect
