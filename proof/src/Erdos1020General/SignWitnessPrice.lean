import Erdos1020General.SignWitnessSparse

/-! Clearing the positive coefficient denominator and the reciprocal floor.
Only the residual of column four is shifted. Its input errors keep their
original absolute majorant. -/

open Finset
namespace Erdos1020.Slice.SignWitness
open Certificate

def adjust (l : ℕ) (v : Z) (j : ℕ) (x : Z) : Z :=
  if v.negative then
    if j = 0 then (x.scale l).add v else if j = 4 then .zero else x.scale l
  else x.scale l

def charge (n : ℕ) (w : ℕ → Z) (l : ℕ) (v : Z) (j b : ℕ) (a : Col) : Z :=
  let y := adjust l v j (residual n w a)
  (if j = 0 then y else (⟨b*y.absN,0⟩ : Z)).add ⟨l*b*error n w a,0⟩

def upper (n : ℕ) (w : ℕ → Z) (l : ℕ) (a : Table) (bs : List ℕ) : Z :=
  scan (charge n w l (residual n w (atCol a 4))) 0 a bs

noncomputable section
abbrev C := Coeff (Fin 0)

def constant (v : ℝ) : C := ⟨v,fun _ => 0⟩
def point : Fin 0 → ℝ := fun _ => 0
def combine : Option (Fin 0) → Option (Fin 0) → Option (Fin 0) := fun _ _ => none

theorem compat : compatible combine point point point := by
  rintro (_|i) (_|j) <;> first | exact Fin.elim0 i | exact Fin.elim0 j | simp [basis,combine]

@[simp] theorem eval (p : C) : p.val point = p.center := by simp [Coeff.val,point]
@[simp] theorem top (p : C) : p.top = p.center := by simp [Coeff.top,Coeff.rad]
@[simp] theorem norm (p : C) : p.norm = |p.center| := by simp [Coeff.norm,Coeff.rad]

variable {s : ℕ} {c v : Fin s}

def chosen (c v : Fin s) (l : ℕ) (p : Fin s → C) :=
  if (p v).top < 0 then shift c v p (1/l) else p

def price (c : Fin s) (p : Fin s → C) (B : Fin s → ℝ) (j : Fin s) :=
  if j = c then (p j).center else B j * |(p j).center|

theorem price_total (c : Fin s) (p : Fin s → C) (B : Fin s → ℝ) :
    ∑ j, price c p B j = ceiling c p B := by
  rw [← add_sum_erase _ _ (mem_univ c),ceiling,top]
  refine congrArg₂ (· + ·) (by simp [price]) (sum_congr rfl fun j hj => ?_)
  rw [price,ite_eq_right (mem_erase.mp hj).1,norm]

theorem adjust_val {D l : ℕ} (hD : 0 < (D:ℝ)) (hl : 0 < (l:ℝ))
    (hc : c.val = 0) (hv : v.val = 4) (p : Fin s → C) (j : Fin s)
    {u x : Z} (hu : u.val = D * (p v).center) (hx : x.val = D * (p j).center) :
    (adjust l u j.val x).val = (l:ℝ)*D * (chosen c v l p j).center := by
  have neg : u.negative = true ↔ (p v).top < 0 := by
    rw [Z.negative_iff,hu,top]
    exact ⟨fun h => neg_of_mul_neg_right h hD.le, mul_neg_of_pos_of_neg hD⟩
  have z : j.val = 0 ↔ j = c := by rw [← hc,Fin.ext_iff]
  have w : j.val = 4 ↔ j = v := by rw [← hv,Fin.ext_iff]
  simp only [adjust,chosen,neg,z,w]
  split
  · rw [shift]
    split
    · next eq =>
      subst j
      simp only [Z.val_add,Z.val_scale,hx,hu,Coeff.mix]
      field_simp
    split
    · simp [Coeff.zero]
    rw [Z.val_scale,hx,mul_assoc]
  rw [Z.val_scale,hx,mul_assoc]

theorem charge_val {n D l : ℕ} {w : ℕ → Z} {u : Z} {p : Fin s → C}
    {B : Fin s → ℝ} (hD : 0 < (D:ℝ)) (hl : 0 < (l:ℝ)) (hc : c.val = 0) (hv : v.val = 4)
    (hu : u.val = D * (p v).center) (j : Fin s) {b : ℕ} {a : Col}
    (hb : B j = b) (hx : (residual n w a).val = D * (p j).center) :
    (charge n w l u j.val b a).val =
      (l:ℝ)*D * price c (chosen c v l p) B j + l * B j * error n w a := by
  have e := adjust_val hD hl hc hv p j hu hx
  have z : j.val = 0 ↔ j = c := by rw [← hc,Fin.ext_iff]
  rw [charge,Z.val_add,price,hb]
  congr 1
  · by_cases h : j = c
    · rw [ite_eq_left (z.mpr h),ite_eq_left h,e]
    rw [ite_eq_right (mt z.mp h),ite_eq_right h,Z.val,Nat.cast_mul,Nat.cast_zero,sub_zero,
      Z.abs_cast,e,abs_mul,abs_of_pos (mul_pos hl hD)]
    ring
  simp [Z.val]

#print axioms adjust_val
#print axioms charge_val
end
end Erdos1020.Slice.SignWitness
