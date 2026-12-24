import Erdos1020General.RankThreeDigits
import Erdos1020General.RankThreeInputs
import Erdos1020General.SymbolData

/-! A sparse numerator at rank three, multiplied by one fixed product, is a
difference of two polynomials in `m-4` with natural coefficients. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Parameters

variable {m : ℕ} {s : ℝ}

def hN (n : ℕ) := 23*n^2+205*n+456
def jN (n : ℕ) := 23*n^2+159*n+274
def bN (n : ℕ) := 8*n^2+76*n+180
def cN (n : ℕ) := 8*n^2+60*n+112
def gN (n : ℕ) := (n+4)*(108*n^2+876*n+1752)

theorem quad (s : ℝ) (a b c : ℕ) : Law s (fun n => a*n^2+b*n+c) (a*s^2+b*s+c) :=
  (((Law.const a).mul (Law.var.pow 2)).add ((Law.const b).mul Law.var)).add (Law.const c)

theorem hL (s : ℝ) : Law s hN (23*s^2+205*s+456) := by exact_mod_cast quad s 23 205 456
theorem jL (s : ℝ) : Law s jN (23*s^2+159*s+274) := by exact_mod_cast quad s 23 159 274
theorem bL (s : ℝ) : Law s bN (8*s^2+76*s+180) := by exact_mod_cast quad s 8 76 180
theorem cL (s : ℝ) : Law s cN (8*s^2+60*s+112) := by exact_mod_cast quad s 8 60 112
theorem mL (s : ℝ) : Law s (fun n => n+4) (s+4) := by
  exact_mod_cast (Law.var (s := s)).add (Law.const 4)
theorem gL (s : ℝ) : Law s gN ((s+4)*(108*s^2+876*s+1752)) := by
  have := (mL s).mul (quad s 108 876 1752)
  exact_mod_cast this

/-- The value of one power at the exact inputs of rank three. -/
noncomputable def place (m : ℕ) (d : Power) : ℝ :=
  let i := exactInputs m 3
  i.x^d.m * i.y^d.r * i.b^d.b * i.B^d.B * i.bt^d.bt * i.Bt^d.Bt * (i.change/(1-i.x*i.y))^d.g

noncomputable def number (m : ℕ) (p : P) : ℝ := (p.map fun o => place m o.1 * (o.2:ℝ)).sum

def fits (p : Power) : Bool :=
  Nat.ble p.m 9 && Nat.ble p.r 12 && Nat.ble (p.b+p.g) 8 && Nat.ble (p.B+p.g) 4 &&
    Nat.beq p.bt 0 && Nat.beq p.Bt 0

def mono (n : ℕ) (p : Power) : ℕ :=
  (n+4)^(9-p.m)*3^(12-p.r)*bN n^p.b*cN n^p.B*gN n^p.g*hN n^(8-(p.b+p.g))*jN n^(4-(p.B+p.g))

def lead (n : ℕ) : ℕ := (n+4)^9*3^12*hN n^8*jN n^4

noncomputable def leadR (s : ℝ) := (s+4)^9*3^12*(23*s^2+205*s+456)^8*(23*s^2+159*s+274)^4

theorem lead_law (s : ℝ) : Law s lead (leadR s) := by
  have := ((((mL s).pow 9).mul ((Law.const 3).pow 12)).mul ((hL s).pow 8)).mul ((jL s).pow 4)
  exact this.to (by simp only [leadR]; push_cast; ring)

theorem lead_pos (h : 0 ≤ s) : 0 < leadR s := by unfold leadR; positivity

theorem clear_div {u H : ℝ} (h : H ≠ 0) {k n : ℕ} (l : k ≤ n) :
    (u/H)^k*H^n = u^k*H^(n-k) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left,pow_add,div_pow]
  field_simp

theorem mono_law (hm : 4 ≤ m) (p : Power) (ok : fits p = true) :
    Law ((m:ℝ)-4) (fun n => mono n p)
      (place m p * leadR ((m:ℝ)-4)) := by
  obtain ⟨x,r,b,B,bt,Bt,g⟩ := p
  simp only [fits,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩ := ok
  have h5 := Nat.eq_of_beq_eq_true h5
  have h6 := Nat.eq_of_beq_eq_true h6
  subst h5 h6
  have M : (4:ℝ) ≤ m := by exact_mod_cast hm
  set s : ℝ := (m:ℝ)-4 with hs
  have s0 : 0 ≤ s := by linarith
  have e : (m:ℝ) = s+4 := by linarith
  obtain ⟨i1,i2,i3,i4,i5⟩ := inputs (show 2 ≤ m by omega)
  have L := (((((((mL s).pow (9-x)).mul ((Law.const 3).pow (12-r))).mul ((bL s).pow b)).mul
    ((cL s).pow B)).mul ((gL s).pow g)).mul ((hL s).pow (8-(b+g)))).mul ((jL s).pow (4-(B+g)))
  refine L.to (Eq.symm ?_)
  have t1 : (exactInputs m 3).x = 1/(s+4) := by rw [← e]; exact i1
  have t2 : (exactInputs m 3).y = 1/3 := i2
  set H := 23*s^2+205*s+456 with hH
  set J := 23*s^2+159*s+274 with hJ
  have H0 : H ≠ 0 := by positivity
  have J0 : J ≠ 0 := by positivity
  have t3 : (exactInputs m 3).b = (8*s^2+76*s+180)/H := by
    refine Eq.trans i3 ?_; rw [e,topH]; congr 1 <;> ring
  have t4 : (exactInputs m 3).B = (8*s^2+60*s+112)/J := by
    refine Eq.trans i4 ?_; rw [e,topJ]; congr 1 <;> ring
  have t5 : (exactInputs m 3).change/(1-(exactInputs m 3).x*(exactInputs m 3).y) = (s+4)*(108*s^2+876*s+1752)/(H*J) := by
    refine Eq.trans i5 ?_; rw [e,topH,topJ]; congr 1 <;> ring
  simp only [place,pow_zero,mul_one]
  rw [t5]
  simp only [t1,t2,t3,t4,leadR,← hH,← hJ]
  have a1 := clear_div (u := 1) (show s+4 ≠ 0 by positivity) h1
  have a2 := clear_div (u := 1) (show (3:ℝ) ≠ 0 by norm_num) h2
  have a3 : ((8*s^2+76*s+180)/H)^b*(((s+4)*(108*s^2+876*s+1752))/(H*J))^g*
      ((8*s^2+60*s+112)/J)^B*(H^8*J^4) = (8*s^2+76*s+180)^b*(8*s^2+60*s+112)^B*
      ((s+4)*(108*s^2+876*s+1752))^g*H^(8-(b+g))*J^(4-(B+g)) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le h4
    rw [hd,hc,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    simp only [div_pow,mul_pow,pow_add]
    field_simp
  rw [one_pow,one_mul] at a1 a2
  push_cast
  linear_combination ((3:ℝ)^(12-r)*((8*s^2+76*s+180)/H)^b*(((s+4)*(108*s^2+876*s+1752))/(H*J))^g*
      ((8*s^2+60*s+112)/J)^B*(H^8*J^4))*a1 +
    ((1/(s+4))^x*(s+4)^9*((8*s^2+76*s+180)/H)^b*(((s+4)*(108*s^2+876*s+1752))/(H*J))^g*
      ((8*s^2+60*s+112)/J)^B*(H^8*J^4))*a2 + ((s+4)^(9-x)*(3:ℝ)^(12-r))*a3

def plus (n : ℕ) : P → ℕ
  | [] => 0
  | (p,v)::l => mono n p * v.toNat + plus n l

def minus (n : ℕ) : P → ℕ
  | [] => 0
  | (p,v)::l => mono n p * (-v).toNat + minus n l

def roomy : P → Bool
  | [] => true
  | (p,_)::l => fits p && roomy l

/-- The common factor removes every denominator from a numerator. -/
theorem clear (hm : 4 ≤ m) : ∀ (p : P), roomy p = true → ∃ x y : ℝ,
    Law ((m:ℝ)-4) (fun n => plus n p) x ∧ Law ((m:ℝ)-4) (fun n => minus n p) y ∧
    number m p * leadR ((m:ℝ)-4) = x-y
  | [],_ => ⟨_,_,Law.const 0,Law.const 0,by simp [number]⟩
  | (p,v)::l,ok => by
    simp only [roomy,Bool.and_eq_true] at ok
    obtain ⟨x,y,hx,hy,e⟩ := clear hm l ok.2
    have h := mono_law hm p ok.1
    refine ⟨_,_,(h.mul (Law.const v.toNat)).add hx,(h.mul (Law.const (-v).toNat)).add hy,?_⟩
    have c : (v:ℝ) = (v.toNat:ℝ) - ((-v).toNat:ℝ) := by
      have : v = (v.toNat:ℤ) - ((-v).toNat:ℤ) := by omega
      exact_mod_cast congrArg (Int.cast (R := ℝ)) this
    simp only [number,List.map_cons,List.sum_cons] at e ⊢
    rw [add_mul,e,c]
    ring

#print axioms mono_law
#print axioms clear
end Erdos1020.RankThree
