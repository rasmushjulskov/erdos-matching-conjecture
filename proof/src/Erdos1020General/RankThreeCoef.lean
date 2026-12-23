import Erdos1020General.RankThreeTerms

/-! Each graph coefficient times one common polynomial equals a tabulated
polynomial in `m-4`. One identity of natural numbers checks a coefficient
for every matching parameter at least four. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Parameters

abbrev base : ℕ := 2^384

variable {m : ℕ} {D : Bank} {a b A : ℕ → ℕ} {c : ℕ → Frac} {Q i : ℕ} {s : ℝ}

/-- Numerators and denominators of the gates have five lanes of 32 bits. -/
def top (a : ℕ → ℕ) (n : ℕ) : List ℕ → ℕ
  | [] => 1
  | i::l => spread 32 5 (a i) n * top a n l

noncomputable def topR (s : ℝ) (a : ℕ → ℕ) : List ℕ → ℝ
  | [] => 1
  | i::l => real s 32 5 (a i) * topR s a l

theorem top_law (s : ℝ) (a : ℕ → ℕ) : ∀ l, Law s (fun n => top a n l) (topR s a l)
  | [] => (Law.const 1).to (by simp [topR])
  | i::l => (real_law s 32 5 (a i)).mul (top_law s a l)

/-- Two sides agree at the base and are small at one. -/
def agree (f g : ℕ → ℕ) : Bool :=
  Nat.beq (f base) (g base) && (Nat.blt (f 1) base && Nat.blt (g 1) base)

theorem agree_eq {f g : ℕ → ℕ} {x y : ℝ} (h : agree f g = true) (u : Law s f x) (v : Law s g y) :
    x = y := by
  simp only [agree,Bool.and_eq_true] at h
  have blt {i j : ℕ} (e : Nat.blt i j = true) : i < j := by simpa [Nat.blt_eq] using e
  exact u.eq v base (blt h.2.1) (blt h.2.2) (Nat.eq_of_beq_eq_true h.1)

def gateOk (D : Bank) (a b : ℕ → ℕ) (i : ℕ) : Bool :=
  let p := entry D i
  roomy p && (Nat.blt 0 (spread 32 5 (a i) 0) && (Nat.blt 0 (spread 32 5 (b i) 0) &&
    agree (fun n => plus n p * spread 32 5 (b i) n)
      (fun n => minus n p * spread 32 5 (b i) n + spread 32 5 (a i) n * lead n)))

theorem gate (hm : 4 ≤ m) (h : gateOk D a b i = true) :
    0 < real ((m:ℝ)-4) 32 5 (a i) ∧ 0 < real ((m:ℝ)-4) 32 5 (b i) ∧
    number m (entry D i) = real ((m:ℝ)-4) 32 5 (a i) / real ((m:ℝ)-4) 32 5 (b i) := by
  simp only [gateOk,Bool.and_eq_true] at h
  have M : (0:ℝ) ≤ (m:ℝ)-4 := by linarith [show (4:ℝ) ≤ m by exact_mod_cast hm]
  have blt {i j : ℕ} (e : Nat.blt i j = true) : i < j := by simpa [Nat.blt_eq] using e
  have pa := (real_law ((m:ℝ)-4) 32 5 (a i)).pos M (blt h.2.1)
  have pb := (real_law ((m:ℝ)-4) 32 5 (b i)).pos M (blt h.2.2.1)
  refine ⟨pa,pb,?_⟩
  obtain ⟨x,y,hx,hy,e⟩ := clear hm _ h.1
  have q := agree_eq h.2.2.2 (hx.mul (real_law _ 32 5 (b i)))
    ((hy.mul (real_law _ 32 5 (b i))).add ((real_law _ 32 5 (a i)).mul (lead_law _)))
  rw [eq_div_iff pb.ne']
  apply mul_right_cancel₀ (lead_pos M).ne'
  linear_combination q + real ((m:ℝ)-4) 32 5 (b i) * e

/-- The value of a fraction at the exact inputs of rank three. -/
noncomputable def fraction (m : ℕ) (D : Bank) (c : Frac) : ℝ :=
  number m c.num / (c.ds.map fun i => number m (entry D i)).prod

def coefOk (a b : ℕ → ℕ) (c : ℕ → Frac) (Q : ℕ) (A : ℕ → ℕ) (i : ℕ) : Bool :=
  Nat.beq (A i) 0 || (let p := c i
    roomy p.num && ((p.ds.all fun j => Nat.blt j 60 && !(Nat.beq (a j) 0)) &&
    agree (fun n => plus n p.num * (top b n p.ds * spread 128 28 Q n) +
        bias n (2^127) 28 * (lead n * top a n p.ds))
      (fun n => minus n p.num * (top b n p.ds * spread 128 28 Q n) +
        spread 128 28 (A i) n * (lead n * top a n p.ds))))

def Gates (D : Bank) (a b : ℕ → ℕ) := ∀ j < 60, a j ≠ 0 → gateOk D a b j = true

theorem products (hm : 4 ≤ m) (g : Gates D a b) : ∀ l : List ℕ,
    (l.all fun j => Nat.blt j 60 && !(Nat.beq (a j) 0)) = true →
    0 < topR ((m:ℝ)-4) a l ∧ 0 < topR ((m:ℝ)-4) b l ∧
    (l.map fun i => number m (entry D i)).prod = topR ((m:ℝ)-4) a l / topR ((m:ℝ)-4) b l
  | [],_ => by simp [topR]
  | i::l,h => by
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨p,q,e⟩ := products hm g l h.2
    have lt : i < 60 := by simpa [Nat.blt_eq] using h.1.1
    have ne : a i ≠ 0 := fun e => by rw [e] at h; simp at h
    obtain ⟨p',q',e'⟩ := gate hm (g i lt ne)
    refine ⟨mul_pos p' p,mul_pos q' q,?_⟩
    rw [List.map_cons,List.prod_cons,e,e',topR,topR,div_mul_div_comm]

/-- Every tabulated coefficient is exact for all matching parameters at least four. -/
theorem coef (hm : 4 ≤ m) (g : Gates D a b) (h : coefOk a b c Q A i = true) (live : A i ≠ 0) :
    fraction m D (c i) * real ((m:ℝ)-4) 128 28 Q = signed ((m:ℝ)-4) 128 (2^127) 28 (A i) := by
  simp only [coefOk,Bool.or_eq_true,Bool.and_eq_true] at h
  have h := h.resolve_left (fun e => live (Nat.eq_of_beq_eq_true e))
  have M : (0:ℝ) ≤ (m:ℝ)-4 := by linarith [show (4:ℝ) ≤ m by exact_mod_cast hm]
  obtain ⟨p,q,e⟩ := products hm g (c i).ds (by simpa using h.2.1)
  obtain ⟨x,y,hx,hy,z⟩ := clear hm _ h.1
  set t := (m:ℝ)-4
  have w := (top_law t b (c i).ds).mul (real_law t 128 28 Q)
  have v := (lead_law t).mul (top_law t a (c i).ds)
  have r := agree_eq h.2.2 ((hx.mul w).add ((bias_law t (2^127) 28).mul v))
    ((hy.mul w).add ((real_law t 128 28 (A i)).mul v))
  rw [fraction,e,signed,div_div_eq_mul_div,div_mul_eq_mul_div,div_eq_iff p.ne']
  apply mul_right_cancel₀ (lead_pos M).ne'
  linear_combination r + topR t b (c i).ds * real t 128 28 Q * z

#print axioms gate
#print axioms coef
end Erdos1020.RankThree
