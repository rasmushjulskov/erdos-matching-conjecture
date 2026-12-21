import Erdos1020General.CodeReflexive

/-! Literal six-variable formulas used by the numerical evaluator. -/

namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains

inductive Field where
  | m | r | b | B | bt | Bt
  deriving DecidableEq, Repr

noncomputable def Field.atVars (s : Wire.Vars) : Field → ℝ
  | .m => s.m
  | .r => s.r
  | .b => s.b
  | .B => s.B
  | .bt => s.bt
  | .Bt => s.Bt

def p0 : Term Field := (.sub (.mul (.add (.atom .m) .one) (.atom .r)) .one)
def p1 : Term Field := (.div (.sub p0 .one) (.sub p0 (.atom .r)))
def p2 : Term Field := (.div (.sub (.atom .r) .one) (.sub (.sub p0 (.atom .r)) .one))
def p3 : Term Field := (.div (.sub (.atom .r) (.nat 2)) (.sub (.sub p0 (.atom .r)) (.nat 2)))
def p4 : Term Field := (.div (.mul (.atom .b) (.sub (.atom .r) .one)) (.add (.sub (.atom .r) .one) (.atom .b)))
def p5 : Term Field := (.div (.mul (.atom .r) (.atom .b)) (.add (.sub (.atom .r) .one) (.atom .b)))
def p6 : Term Field := (.div (.mul (.atom .B) (.sub (.atom .r) .one)) (.add (.sub (.atom .r) .one) (.atom .B)))
def p7 : Term Field := (.div (.mul (.atom .r) (.atom .B)) (.add (.sub (.atom .r) .one) (.atom .B)))
def p8 : Term Field := (.mul (.atom .bt) (.sub (.sub (.atom .r) .one) .one))
def p9 : Term Field := (.add (.sub (.sub (.atom .r) .one) .one) (.atom .bt))
def p10 : Term Field := (.div (.mul (.sub (.atom .r) .one) (.atom .bt)) p9)
def p11 : Term Field := (.mul (.atom .Bt) (.sub (.sub (.atom .r) .one) .one))
def p12 : Term Field := (.add (.sub (.sub (.atom .r) .one) .one) (.atom .Bt))
def p13 : Term Field := (.div (.mul (.sub (.atom .r) .one) (.atom .Bt)) p12)
def p14 : Term Field := (.mul (.div p8 p9) (.sub (.atom .r) .one))
def p15 : Term Field := (.mul (.atom .m) (.sub (.atom .r) (.nat 2)))
def p16 : Term Field := (.div (.mul p10 (.sub (.atom .r) (.nat 2))) (.add p15 .one))
def p17 : Term Field := (.add (.mul (.atom .m) (.sub (.atom .r) .one)) .one)
def p18 : Term Field := (.div (.mul (.atom .m) (.sub (.atom .r) .one)) p17)
def p19 : Term Field := (.mul (.div .one (.atom .m)) (.sub .one (.div .one (.atom .r))))
def p20 : Term Field := (.sub (.add .one p19) (.div .one (.atom .m)))
def p21 : Term Field := (.mul (.div .one (.atom .m)) (.div .one (.atom .r)))
def p22 : Term Field := (.mul (.add .one p19) (.sub (.add .one p19) p21))
def p23 : Term Field := (.mul (.mul (.atom .B) (.div .one (.atom .r))) p5)
def p24 : Term Field := (.sub (.add p4 p23) (.mul p23 (.add .one p19)))
def p25 : Term Field := (.mul (.div (.sub (.add .one p19) p21) p20) p24)
def p26 : Term Field := (.mul (.div p20 p22) (.pow (.div p25 (.atom .b)) 2))
def p27 : Term Field := (.mul (.add .one (.div .one (.atom .m))) (.sub .one (.div .one (.atom .r))))
def p28 : Term Field := (.add .one (.div (.div .one (.atom .r)) p27))
def p29 : Term Field := (.mul (.div (.nat 17) (.nat 20)) (.mul p26 p28))
def p30 : Term Field := (.sub .one (.add (.sub p5 p4) (.div .one (.nat 10))))
def p31 : Term Field := (.sub (.atom .B) (.mul (.sub (.atom .B) (.atom .b)) p30))
def p32 : Term Field := (.mul (.mul p1 (.atom .B)) (.div .one (.atom .r)))
def p33 : Term Field := (.mul (.sub .one (.atom .b)) (.sub .one (.sub p5 p4)))
def p34 : Term Field := (.div p0 (.add (.sub p0 (.atom .r)) .one))
def p35 : Term Field := (.div (.mul (.mul p32 (.sub .one p33)) p34) (.atom .b))
def p36 : Term Field := (.sub (.div (.mul p1 p31) (.atom .b)) p35)
def p37 : Term Field := (.add (.sub .one (.atom .B)) (.mul (.atom .B) (.div .one (.atom .r))))
def p38 : Term Field := (.mul (.mul p37 (.sub .one (.atom .b))) p34)
def p39 : Term Field := (.mul (.sub (.sub (.atom .B) (.atom .b)) p38) p30)
def p40 : Term Field := (.mul p1 (.add (.sub .one (.atom .B)) p39))
def p41 : Term Field := (.add (.mul (.sub .one (.atom .b)) (.atom .b)) (.pow (.sub (.atom .B) (.atom .b)) 2))
def p42 : Term Field := (.div (.mul p41 (.sub .one (.sub p5 p4))) (.mul (.atom .b) (.atom .b)))
def p43 : Term Field := (.mul (.div (.nat 11) (.nat 10)) (.mul p26 p28))
def p44 : Term Field := (.add (.sub p5 p4) (.div (.nat 3) (.nat 10)))
def p45 : Term Field := (.mul (.sub (.atom .B) (.atom .b)) (.sub .one p44))
def p46 : Term Field := (.div (.mul p1 (.sub (.atom .B) p45)) (.atom .b))
def p47 : Term Field := (.sub .one (.mul (.sub .one (.atom .b)) p30))
def p48 : Term Field := (.div (.mul (.mul p32 p47) p34) (.atom .b))
def p49 : Term Field := (.mul (.sub (.sub (.atom .B) (.atom .b)) p38) (.sub .one p44))
def p50 : Term Field := (.mul p1 (.add (.sub .one (.atom .B)) p49))
def p51 : Term Field := (.div (.mul p41 p30) (.mul (.atom .b) (.atom .b)))
def p52 : Term Field := (.mul (.sub (.atom .B) (.atom .b)) (.sub .one (.div (.nat 61) (.nat 100))))
def p53 : Term Field := (.div (.mul p1 (.sub (.atom .B) p52)) (.atom .b))
def p54 : Term Field := (.mul (.sub .one (.atom .b)) (.sub .one p44))
def p55 : Term Field := (.div (.mul (.mul p32 (.sub .one p54)) p34) (.atom .b))
def p56 : Term Field := (.mul (.sub (.sub (.atom .B) (.atom .b)) p38) (.sub .one (.div (.nat 61) (.nat 100))))
def p57 : Term Field := (.mul p1 (.add (.sub .one (.atom .B)) p56))
def p58 : Term Field := (.div (.mul p41 (.sub .one p44)) (.mul (.atom .b) (.atom .b)))
def p59 : Term Field := (.div .one (.mul (.nat 2) (.add (.atom .m) .one)))

def parameter (a : Wire.Area) (z : Region) : Wire.Key → Term Field
  | .m => (.atom .m)
  | .r => (.atom .r)
  | .N => p0
  | .b => (.atom .b)
  | .B => (.atom .B)
  | .bt => (.atom .bt)
  | .Bt => (.atom .Bt)
  | .rho => (.div (.atom .r) (.sub p0 (.atom .r)))
  | .fac => p1
  | .lo => p2
  | .hi => (.mul p2 p3)
  | .D => p4
  | .E => p5
  | .Dm => p6
  | .Fm => p7
  | .dk => (.div p8 p9)
  | .fk => p10
  | .dm => (.div p11 p12)
  | .fm => p13
  | .newUpper => (.add (.div p8 p9) (.div p14 p15))
  | .newLower => (.add p10 p16)
  | .T1 => (.mul p18 p5)
  | .eStar => (.sub p5 p4)
  | .eLo => match z with
    | .low | .high | .small | .medium | .large => (.sub p5 p4)
    | .middle => (.add (.sub p5 p4) (.div .one (.nat 10)))
    | .far => p44
  | .eHi => match z with
    | .low | .high | .small | .medium | .large => (.add (.sub p5 p4) (.div .one (.nat 10)))
    | .middle => p44
    | .far => (.div (.nat 61) (.nat 100))
  | .vLo => match a,z with
    | .four,.low | .four,.middle | .four,.far | .grid,.low | .grid,.middle | .grid,.far | .x,.low | .x,.middle | .x,.far | .y,.low | .y,.middle | .y,.far | .corner,.middle | .corner,.far => (.div .one (.nat 1000))
    | .four,.high | .grid,.high | .x,.high | .y,.high | .corner,.high => p43
    | .four,.small | .four,.medium | .four,.large | .grid,.small | .grid,.medium | .grid,.large | .x,.small | .x,.medium | .x,.large | .y,.small | .y,.medium | .y,.large | .corner,.small | .corner,.medium | .corner,.large => p29
    | .corner,.low => (.div .one (.nat 16))
  | .vHi => match z with
    | .low => p29
    | .high | .middle | .far => (.div (.nat 9) (.nat 4))
    | .small | .medium | .large => p43
  | .Cu => match z with
    | .low | .high | .small | .medium | .large => p36
    | .middle => (.sub p46 p48)
    | .far => (.sub p53 p55)
  | .Ju => match z with
    | .low | .high | .small | .medium | .large => (.div p40 (.atom .b))
    | .middle => (.div p50 (.atom .b))
    | .far => (.div p57 (.atom .b))
  | .Vmax => match z with
    | .low | .high | .small | .medium | .large => p42
    | .middle => p51
    | .far => p58
  | .baseRate => match z with
    | .low | .high | .middle | .far | .small => (.div (.nat 3) (.nat 100))
    | .medium => (.div (.nat 7) (.nat 50))
    | .large => (.div (.nat 13) (.nat 50))
  | .highRate => match z with
    | .low | .high | .middle | .far | .large => .one
    | .small => (.div (.nat 7) (.nat 50))
    | .medium => (.div (.nat 13) (.nat 50))
  | .piMin => match a with
    | .four => (.div .one (.nat 25))
    | .grid | .x | .y | .corner => p59
  | .awayMin => match a with
    | .four => (.div .one (.nat 30))
    | .grid | .x => (.div .one (.nat 25))
    | .y | .corner => (.div .one (.nat 20))
  | .amplitude => match a with
    | .four => .one
    | .grid | .x | .y | .corner => (.div (.nat 3) (.nat 4))

noncomputable def interpret (s : Wire.Vars) := value (fun _ => 0) (Field.atVars s)

set_option maxHeartbeats 6000000 in
theorem parameter_ok (s : Wire.Vars) (a : Wire.Area) (z : Region) (k : Wire.Key) :
    interpret s (parameter a z k) = Wire.numeric s a z k := by
  cases k with
  | m => code_refl
  | r => code_refl
  | N => code_refl
  | b => code_refl
  | B => code_refl
  | bt => code_refl
  | Bt => code_refl
  | rho => code_refl
  | fac => code_refl
  | lo => code_refl
  | hi => code_refl
  | D => code_refl
  | E => code_refl
  | Dm => code_refl
  | Fm => code_refl
  | dk => code_refl
  | fk => code_refl
  | dm => code_refl
  | fm => code_refl
  | newUpper => code_refl
  | newLower => code_refl
  | T1 => code_refl
  | eStar => code_refl
  | eLo => cases z <;> code_refl
  | eHi => cases z <;> code_refl
  | vLo => cases a <;> cases z <;> code_refl
  | vHi => cases z <;> code_refl
  | Cu => cases z <;> code_refl
  | Ju => cases z <;> code_refl
  | Vmax => cases z <;> code_refl
  | baseRate => cases z <;> code_refl
  | highRate => cases z <;> code_refl
  | piMin => cases a <;> code_refl
  | awayMin => cases a <;> code_refl
  | amplitude => cases a <;> code_refl

#print axioms parameter_ok
end Erdos1020.Slice.Traces.Moments.Code
