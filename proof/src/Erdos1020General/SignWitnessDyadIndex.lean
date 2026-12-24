import Erdos1020General.DyadRoster

/-! Indexed arrays for staged evaluation of the existing Dyad verifier.
A table is produced by a function on natural numbers. The proof of an
individual entry can be checked without reducing a whole Array. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad
variable {α β γ : Type} {i j k n m u : ℕ}

def part (i n : ℕ) (f : ℕ → α) := (List.range' i n).map f

def vec (n : ℕ) (f : ℕ → α) := (List.range n).toArray.map f

def get (n : ℕ) (f : ℕ → α) (fallback : α) (j : ℕ) :=
  if j < n then f j else fallback

theorem part_add (i n m : ℕ) (f : ℕ → α) :
    part i (n+m) f = part i n f ++ part (i+n) m f := by
  simp only [part,← List.map_append,List.range'_append_1]

theorem part_cons (i n : ℕ) (f : ℕ → α) :
    part i (n+1) f = f i :: part (i+1) n f := by
  rw [part,List.range'_succ,List.map_cons]
  rfl

theorem vec_list (n : ℕ) (f : ℕ → α) : (vec n f).toList = part 0 n f := by
  simp [vec,part,List.range_eq_range']

theorem vec_size (n : ℕ) (f : ℕ → α) : (vec n f).size = n := by simp [vec]

theorem vec_get (n : ℕ) (f : ℕ → α) (a : α) (i : ℕ) :
    ((vec n f)[i]?).getD a = get n f a i := by
  by_cases h : i < n
  · rw [vec,Array.getElem?_map,List.getElem?_toArray,List.getElem?_range h]
    simp [get,h]
  rw [Array.getElem?_eq_none (by rw [vec_size]; omega)]
  simp [get,h]

theorem vec_map (n : ℕ) (f : ℕ → α) (g : α → β) :
    (vec n f).map g = vec n (fun i => g (f i)) := by
  simp only [vec,Array.map_map,Function.comp_def]

theorem vec_push (n : ℕ) (f : ℕ → α) : (vec n f).push (f n) = vec (n+1) f := by
  apply Array.toList_inj.mp
  rw [Array.toList_push,vec_list,vec_list,part_add,Nat.zero_add]
  simp [part]

theorem vec_zip (n : ℕ) (f : ℕ → α) (g : ℕ → β) (h : α → β → γ) :
    Array.zipWith h (vec n f) (vec n g) = vec n (fun i => h (f i) (g i)) := by
  simp only [vec,Array.zipWith_map,Array.zipWith_self]

def every (f : ℕ → Bool) (i n : ℕ) := (List.range' i n).all f

theorem together {f : ℕ → Bool} (a : every f i n = true) (b : every f j m = true)
    (low : i+n = j) (len : n+m = u) : every f i u = true := by
  subst j u
  rw [every,← List.range'_append_1,List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem every_at {f : ℕ → Bool} (a : every f 0 n = true) (h : i < n) :
    f i = true := by
  rw [every,List.all_eq_true] at a
  exact a i (by simp [List.mem_range'_1,h])

theorem vectors {f g : ℕ → α} (e : ∀ i < n, f i = g i) : vec n f = vec n g := by
  apply Array.toList_inj.mp
  rw [vec_list,vec_list,part,part]
  exact List.map_congr_left fun i h => e i (by simpa [List.mem_range'_1] using h)

def sameBall (a b : Ball) : Bool :=
  decide (a.data = b.data) && a.err == b.err && a.ok == b.ok

theorem ball_eq {a b : Ball} (h : sameBall a b = true) : a = b := by
  cases a; cases b
  simp [sameBall, and_assoc] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

def checkBall (f g : ℕ → Ball) (i : ℕ) := sameBall (f i) (g i)

theorem balls {f g : ℕ → Ball} (e : every (checkBall f g) 0 n = true) :
    vec n f = vec n g := vectors (fun _ h => ball_eq (every_at e h))

theorem parts {f g : ℕ → Ball} (e : every (checkBall f g) 0 n = true) :
    part 0 n f = part 0 n g := by rw [← vec_list,← vec_list,balls e]

#print axioms vec_get
#print axioms vec_push
#print axioms together
#print axioms balls
#print axioms parts
end Erdos1020.Slice.SignWitness.Replay
