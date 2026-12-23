import Erdos1020General.SignWitnessDyadIndex
import Erdos1020General.SignWitnessPack
import Erdos1020General.StampLiteral

/-! Compare the layout constructed by the independent numerical proof
with the layout used for the row calculation. Only small parts of each
array are examined at a time. -/

namespace Erdos1020.Stamp.Archive
open Symbolic Slice.SignWitness.Replay
variable {n k i : ℕ}

abbrev Stream := ℕ → ℕ
abbrev Forms := ℕ → Terms ℕ ℤ
abbrev Columns := ℕ → List Bunch

def signed (a : ℕ) : ℤ := if a%2 = 0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)

def monomial (x : ℕ) : Power :=
  ⟨x%256,(x >>> 8)%256,(x >>> 16)%256,(x >>> 24)%256,(x >>> 32)%256,
    (x >>> 40)%256,x >>> 48⟩

def bunch (r : Stream) (x : ℕ) : Bunch :=
  ⟨(x >>> 16)%65536,part (x >>> 32) (x%65536) r⟩

def block {α : Type} (f : ℕ → α) (x : ℕ) := part (x >>> 16) (x%65536) f

def term (x : ℕ) : ℕ × ℤ := (x%65536,signed (x >>> 16))

def unpack (n : ℕ) (u : ℕ → Power) (a : Forms) (d : ℕ → List ℕ) (i : ℕ) : Frac :=
  ⟨(a i).map (fun (j,v) => (get n u {} j,v)),d i⟩

def same (n : ℕ) (u : ℕ → Power) (a : Forms) (d : ℕ → List ℕ) (p : Palette) (i : ℕ) :=
  decide (unpack n u a d i = p i)

theorem ofFn_vec {α : Type} (n : ℕ) (f : ℕ → α) :
    (Array.ofFn fun i : Fin n => f i.val) = vec n f := by
  apply Array.ext
  · rw [Array.size_ofFn,vec_size]
  intro i hi hj
  simp [vec] at hi hj ⊢

theorem palette {u : ℕ → Power} {a : Forms} {d : ℕ → List ℕ} {p : Palette}
    (c : every (same n u a d p) 0 k = true) :
    Array.zipWith Frac.mk (restoreLinear ⟨vec n u,vec k a⟩) (vec k d) =
      (Array.ofFn fun i : Fin k => p i.val) := by
  simp only [restoreLinear,vec_map,vec_zip,ofFn_vec]
  apply vectors
  intro i hi
  have g : unpack n u a d i = p i := of_decide_eq_true (every_at c hi)
  simpa only [unpack,powerAt,vec_get] using g

def labels (l : List Bunch) := l.map fun b => (b.id,b.rows)

theorem labels_inj : Function.Injective labels := by
  apply List.map_injective_iff.mpr
  rintro ⟨u,i⟩ ⟨v,j⟩ e
  change (u,i) = (v,j) at e
  cases e
  rfl

def compare (g : Columns) (s : Print.Columns) (i n : ℕ) :=
  decide ((part i n g).map labels = ((s.drop i).take n).map labels)

theorem columns {g : Columns} {s : Print.Columns}
    (h : compare g s 0 n = true) (len : s.length = n) :
    vec n g = s.toArray := by
  apply Array.toList_inj.mp
  rw [vec_list,List.toList_toArray]
  have e := of_decide_eq_true h
  rw [List.drop_zero,List.take_of_length_le len.le] at e
  exact List.map_injective_iff.mpr labels_inj e

theorem combine {g : Columns} {s : Print.Columns} {i j n m b : ℕ}
    (l : compare g s i n = true) (r : compare g s j m = true)
    (low : i+n = j) (len : n+m = b) : compare g s i b = true := by
  subst j b
  simp only [compare,decide_eq_true_eq] at l r ⊢
  rw [part_add,List.take_add,List.drop_drop,List.map_append,List.map_append,l,r]

#print axioms palette
#print axioms columns
#print axioms combine
end Erdos1020.Stamp.Archive
