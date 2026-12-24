import Erdos1020General.SignWitnessPoint
import Erdos1020General.ReduceAll
import Erdos1020General.CapsClose

/-! A point certificate needs only integers. The sign result for the
decoded centre array is unconditional. To apply it to the row system,
the outstanding obligation is ArithmeticAgreement for that same array. -/

namespace Erdos1020.Slice.SignWitness
open Certificate Erdos1020.Domains Traces.Moments

def divisor (k r : ℕ) : Region → ℕ
  | .low => if 25 ≤ k ∧ 24 ≤ r then 16 else 1000
  | _ => 1000

theorem divisor_pos (k r : ℕ) (z : Region) : 0 < divisor k r z := by
  cases z <;> simp [divisor]
  split <;> decide

theorem floor_eq (k r : ℕ) (z : Region) : Floor k r z = 1/(divisor k r z:ℝ) := by
  cases z <;> by_cases big : 25 ≤ k ∧ 24 ≤ r <;> norm_num [divisor,Floor,floorV,big]

theorem fees_len (k r : ℕ) (z : Region) : (fees k r z).length = width z := by
  obtain ⟨len,_,_,_,e⟩ := (checked k r z).unpack
  rw [← e,List.length_map,len]

namespace Data

def gramOK (d : Data) (k : ℕ) (z : Region) : Bool :=
  factors d.w 6 (shapes k z) d.rs

def total (d : Data) (k r : ℕ) (z : Region) : Z :=
  upper (height k z) d.w (divisor k r z) d.a (fees k r z)

def check (d : Data) (k r : ℕ) (z : Region) : Bool :=
  decide (0 < d.D) && d.gramOK k z && (d.total k r z).negative

noncomputable section

def array (d : Data) (m : ℕ) (z : Region) : ArrayAt m z := d.center

variable {m r : ℕ} {z : Region} {d : Data} {a : ArrayAt m z}

def signOfCover (hr : 3 ≤ r) (h : d.check (m+1) r z = true) (cover : d.covers a) :
    SignData m r z a where
  R := 0
  S := 0
  T := 0
  x := point
  y := point
  t := point
  mult := combine
  w := d.W
  A := d.A
  eps := d.radius
  hx := fun i => Fin.elim0 i
  ht := fun i => Fin.elim0 i
  hm := compat
  ha i j := by rw [eval]; exact cover i j
  factors := by
    simp only [check,Bool.and_eq_true] at h
    simp only [eval,W,constant]
    exact factors_sound (rows (m+1) z).ge h.1.2
  caps := Traces.Pencil.Calc.Caps.checked m hr z
  test := by
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [floor_eq]
    exact accept h.1.1 (divisor_pos _ _ _) rfl rfl (fees_len _ _ _) (fun _ => rfl) h.2

def sign (hr : 3 ≤ r) (h : d.check (m+1) r z = true) :
    SignData m r z (d.array m z) :=
  signOfCover hr h (covers_center d _ _)

theorem numeric (hr : 3 ≤ r) (h : d.check (m+1) r z = true)
    (e : ArithmeticAgreement m r z (d.array m z)) : Numeric z (m+1) r :=
  ⟨_,e,⟨sign hr h⟩⟩

theorem check_of_margin {k M : ℕ} (hD : 0 < d.D) (g : d.gramOK k z = true)
    (hM : 0 < M) (h : (d.total k r z).same ⟨0,M⟩ = true) : d.check k r z = true := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Z.negative_iff,Z.eq_val h]
  refine ⟨⟨hD,g⟩,?_⟩
  simpa only [Z.val,Nat.cast_zero,sub_neg,Nat.cast_pos] using hM

#print axioms signOfCover
#print axioms sign
#print axioms numeric
#print axioms check_of_margin
end
end Data
end Erdos1020.Slice.SignWitness
