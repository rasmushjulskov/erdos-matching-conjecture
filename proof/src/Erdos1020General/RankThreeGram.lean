import Erdos1020General.RankThreeRoot
import Erdos1020General.RankThreeCoef
import Erdos1020General.CertScores

/-! The tabulated weights are Gram entries of polynomial factors. A row packs
its entries, each of three lanes of 40 bits. A weight has five lanes of 80. -/

open Finset
namespace Erdos1020.RankThree
open Slice.Certificate

variable {s : ℝ} {B K o d x y i n : ℕ} {w : ℕ → ℕ}

noncomputable def weight (s : ℝ) (w : ℕ → ℕ) (i : ℕ) : ℝ := signed s 80 (2^79) 5 (w i)

noncomputable def cell (s : ℝ) (x k : ℕ) : ℝ := signed s 40 (2^39) 3 (x / (2^120)^k)

def total (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K+1, x => spread 40 3 x B + total B K (x / 2^120)

def cross (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K+1, x, y => spread 40 3 x B * spread 40 3 y B + cross B K (x / 2^120) (y / 2^120)

theorem inner_rep (s : ℝ) (B : ℕ) : ∀ K x y, Rep s B 4 (K*(3*2^40+3*2^39)^2)
    ((cross B K x y : ℤ) - (bias B (2^39) 3 : ℕ) * ((total B K x : ℤ) + (total B K y : ℕ)) +
      K * (bias B (2^39) 3 : ℕ)^2)
    (∑ k : Fin K, cell s x k * cell s y k)
  | 0,_,_ => by simpa [cross,total] using Rep.zero
  | K+1,x,y => by
    have h := ((signed_rep s B 40 (2^39) 3 x).mul (signed_rep s B 40 (2^39) 3 y)).add
      (inner_rep s B K (x/2^120) (y/2^120))
    have e : (∑ k : Fin (K+1), cell s x k * cell s y k) = signed s 40 (2^39) 3 x *
        signed s 40 (2^39) 3 y + ∑ k : Fin K, cell s (x/2^120) k * cell s (y/2^120) k := by
      rw [Fin.sum_univ_succ]
      congr 1
      · simp [cell]
      · refine sum_congr rfl fun k _ => ?_
        simp only [cell,Fin.val_succ,Nat.div_div_eq_div_mul,pow_succ']
    rw [e]
    have c : (K+1)*(3*2^40+3*2^39)^2 = (3*2^40+3*2^39)*(3*2^40+3*2^39) + K*(3*2^40+3*2^39)^2 := by
      ring
    rw [c]
    convert h using 1
    simp only [cross,total]; push_cast; ring

/-- One entry of a Gram block. The factor two is needed off the diagonal. -/
def pairOk (w : ℕ → ℕ) (o K : ℕ) (r : List ℕ) (i j : ℕ) : Bool :=
  let x := r.getD i 0
  let y := r.getD j 0
  let t := if i = j then 1 else 2
  let g := bias base (2^39) 3
  Nat.beq (spread 80 5 (w (o+(tri i+j))) base + t*(g*(total base K x + total base K y)))
    (t*(cross base K x y + K*(g*g)) + bias base (2^79) 5)

def rowOk (w : ℕ → ℕ) (o K : ℕ) (r : List ℕ) (i : ℕ) : Bool :=
  (List.range (i+1)).all (pairOk w o K r i)

theorem pair_eq {r : List ℕ} {i j : ℕ} (hK : K < 1024) (h : pairOk w o K r i j = true) :
    weight s w (o+(tri i+j)) = (if i = j then 1 else 2) *
      ∑ k : Fin K, cell s (r.getD i 0) k * cell s (r.getD j 0) k := by
  have e := Nat.eq_of_beq_eq_true h
  have a := signed_rep s base 80 (2^79) 5 (w (o+(tri i+j)))
  have b := inner_rep s base K (r.getD i 0) (r.getD j 0)
  have z : (∃ n c, 5*2^80+5*2^79+c < base ∧ Rep s base n c
      ((spread 80 5 (w (o+(tri i+j))) base : ℤ) - (bias base (2^79) 5 : ℕ))
      ((if i = j then 1 else 2) * ∑ k : Fin K, cell s (r.getD i 0) k * cell s (r.getD j 0) k)) := by
    split at e
    · rename_i q
      refine ⟨4,K*(3*2^40+3*2^39)^2,?_,?_⟩
      swap
      · rw [ite_eq_left q,one_mul]
        convert b using 1
        have := congrArg (Nat.cast (R := ℤ)) e
        push_cast at this ⊢
        linear_combination this
      · have : K*(3*2^40+3*2^39)^2 ≤ 1024*(3*2^40+3*2^39)^2 := Nat.mul_le_mul_right _ hK.le
        refine lt_of_le_of_lt (Nat.add_le_add_left this _) (by decide +kernel)
    · rename_i q
      refine ⟨4,2*(K*(3*2^40+3*2^39)^2),?_,?_⟩
      swap
      · rw [ite_eq_right q]
        convert b.twice using 1
        have := congrArg (Nat.cast (R := ℤ)) e
        push_cast at this ⊢
        linear_combination this
      · have : 2*(K*(3*2^40+3*2^39)^2) ≤ 2*(1024*(3*2^40+3*2^39)^2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK.le)
        refine lt_of_le_of_lt (Nat.add_le_add_left this _) (by decide +kernel)
  obtain ⟨n,c,lt,u⟩ := z
  exact a.unique u lt

theorem block {r : List ℕ} (hK : K < 1024) (h : ∀ i < d, rowOk w o K r i = true) :
    ∃ R, Represents (weight s w) o d R := by
  refine represents (K := Fin K) (fun i k => cell s (r.getD i.val 0) k) fun i j l => ?_
  have ok := List.all_eq_true.mp (h i.val i.isLt) j.val
    (List.mem_range.mpr (Nat.lt_succ_of_le l))
  rw [pair_eq hK ok]
  rcases eq_or_lt_of_le l with e | e
  · subst e; simp [triangular,gram]
  · have ne : i.val ≠ j.val := fun q => e.ne' (Fin.ext q)
    simp [triangular,gram,e,ne]

def blank : ℕ := bias (2^80) (2^79) 5

theorem weight_blank (h : Nat.beq (w i) blank = true) : weight s w i = 0 := by
  rw [weight,Nat.eq_of_beq_eq_true h]
  exact signed_zero s 80 (2^79) 5 (by norm_num)

/-- Every block is a checked Gram block or is identically zero. -/
def walk (w dim : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | o, d::ds => (Nat.beq (dim o) d || (List.range (tri d)).all fun i => Nat.beq (w (o+i)) blank) &&
      walk w dim (o+tri d) ds

theorem walked {dim : ℕ → ℕ} (g : ∀ o, dim o ≠ 0 → ∃ R, Represents (weight s w) o (dim o) R) :
    ∀ (ds : List ℕ) (o : ℕ), walk w dim o ds = true → Factored (weight s w) o ds
  | [],_,_ => trivial
  | d::ds,o,h => by
    simp only [walk,Bool.and_eq_true,Bool.or_eq_true] at h
    refine ⟨?_,walked g ds _ h.2⟩
    rcases h.1 with e | e
    · have e := Nat.eq_of_beq_eq_true e
      rcases Nat.eq_zero_or_pos d with z | z
      · subst z
        exact represents_zero fun i hi => absurd hi (by simp [tri])
      · rw [← e]; exact g o (by omega)
    · exact represents_zero fun i hi =>
        weight_blank (List.all_eq_true.mp e i (List.mem_range.mpr hi))

#print axioms inner_rep
#print axioms block
#print axioms walked
end Erdos1020.RankThree
