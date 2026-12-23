import Erdos1020General.StampRoute

/-! Join certifications of row intervals while retaining their concrete
lists, so they can be used again in a different parameter range. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
open Pocket.Fast (Batch Source)
open Common
variable {a b : Wire.Area} {z v : Region} {s : Point} {f : Key → ℝ} {i j k n m r d c : ℕ}
    {l u o : Batch} {p q : Palette} {α β : ℕ → ℕ} {S : Source} {w : Frame}

def Numbered (S : Source) (i n k : ℕ) (l : Batch) : Prop :=
  Pocket.Fast.fits S i l = true ∧ l.length = n ∧ Pocket.Fast.mass l = k

theorem Numbered.join (h : Numbered S i n k l) (g : Numbered S j d c u)
    (e : i+n = j) : Numbered S i (n+d) (k+c) (l++u) := by
  obtain ⟨hl,rfl,rfl⟩ := h
  obtain ⟨hu,rfl,rfl⟩ := g
  exact ⟨Pocket.Fast.fits_join hl hu e,List.length_append,by simp [Pocket.Fast.mass]⟩

noncomputable section

def Interval (a : Wire.Area) (z : Region) (p : Palette) (S : Source) (i n k : ℕ) (l : Batch) :=
  RowsAt a z p i n l ∧ Numbered S i n k l

theorem Interval.join (h : Interval a z p S i n k l) (g : Interval a z p S j d c u)
    (e : i+n = j) : Interval a z p S i (n+d) (k+c) (l++u) :=
  ⟨h.1.join g.1 e,h.2.join g.2 e⟩

theorem Interval.direct (h : check w a z p i l = true) (g : Numbered S i n k l) :
    Interval a z p S i n k l :=
  ⟨RowsAt.of_check h g.2.1,g⟩

theorem Interval.finish {cols : Print.Columns}
    (h : Interval a z (Print.palette m p) (Print.source cols) 0 n k l)
    (len : n = size a z) (num : k = (Pocket.Fast.unpack (Print.source cols)).length) :
    Aligned a z (Print.layout m p cols) :=
  h.1.finish h.2.1 len (h.2.2.2.trans num)

def Port (a : Wire.Area) (z : Region) (α : ℕ → ℕ) (o : Batch) (r : ℕ)
    (b : Wire.Area) (v : Region) (β : ℕ → ℕ) (S : Source) (i n k : ℕ) (l : Batch) :=
  Matches a z α (part r n o) b v β l ∧ Numbered S i n k l

theorem Port.join {t : ℕ}
    (h : Port a z α o r b v β S i n k l) (g : Port a z α o t b v β S j d c u)
    (e : i+n = j) (e' : r+n = t) :
    Port a z α o r b v β S i (n+d) (k+c) (l++u) := by
  refine ⟨?_,h.2.join g.2 e⟩
  have eq : part r (n+d) o = part r n o ++ part t d o := by
    simp only [part,List.take_add,List.drop_drop,e']
  rw [eq]
  exact h.1.join g.1

theorem Port.done (h : Port a z α o r b v β S i n k l) (g : RowsAt a z p 0 d o)
    (ok : r+n ≤ d) (e : EqualPart a z r b v i n)
    {D : Palette} (hp : p = D ∘ α) (hq : q = D ∘ β) :
    Interval b v q S i n k l := by
  have base := g.partOf r n ok
  rw [Nat.zero_add] at base
  exact ⟨base.move e h.1 hp hq,h.2⟩

/-- Zero is reserved for an invalid index in the shared dictionary. -/
def redirect (n : ℕ) (h : ℕ → ℕ) (i : ℕ) := if i < n then h i else 0

theorem reroute {D : Palette} (h : D 0 = Frac.nat 0) (n : ℕ) (α : ℕ → ℕ) :
    Print.palette n (D ∘ α) = D ∘ redirect n α := by
  funext i
  simp only [Print.palette,Function.comp_def,redirect]
  split <;> first | rfl | exact h.symm

def extend (n : ℕ) (p q : Palette) (i : ℕ) :=
  if i = 0 then Frac.nat 0 else if i ≤ n then p (i-1) else q i

theorem old_palette (n : ℕ) (p q : Palette) :
    Print.palette n p = extend n p q ∘ redirect n Nat.succ := by
  funext i
  by_cases h : i < n
  · simp [Print.palette,extend,redirect,h,Nat.succ_le_of_lt h]
  · simp [Print.palette,extend,redirect,h]

end
#print axioms Interval.finish
#print axioms Port.done
#print axioms reroute
#print axioms old_palette
end Erdos1020.Stamp
