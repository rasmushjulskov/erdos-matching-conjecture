import Erdos1020General.StampMask

/-! Common intervals for the remaining regions. The masks and ranges are
checked on the actual expressions, including referenced subexpressions. -/

namespace Erdos1020.Stamp.Common
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {a b : Wire.Area} {z v : Region} {s : Wire.Vars} {i j d n : ℕ}

def constant : Mask := ⟨false,false,false,false,false⟩
def edges : Mask := ⟨true,false,false,false,false⟩
def centralVars : Mask := ⟨true,true,false,false,false⟩
def ratesOnly : Mask := ⟨true,true,true,false,false⟩
def measured : Mask := ⟨true,true,true,false,true⟩

def Supported (l : List (Term Entry)) (c : Mask) (d n : ℕ) :=
  d+n ≤ l.length ∧ c.covers ((l.drop d).take n) = true

theorem Supported.exchange {l : List (Term Entry)} {c : Mask}
    (h : Supported l c d n) (p : TermsAt a z i l) (q : TermsAt b v j l)
    (e : c.agree a z b v) : EqualPart a z (i+d) b v (j+d) n :=
  p.partial_eq q e h.1 h.2

theorem constant_agree (a : Wire.Area) (z : Region) (b : Wire.Area) (v : Region) :
    constant.agree a z b v := by
  intro k h
  cases k <;> first | rfl | contradiction

theorem EqualPart.join {r k t : ℕ}
    (h : EqualPart a z i b v j n) (g : EqualPart a z r b v k t)
    (hr : i+n = r) (hk : j+n = k) : EqualPart a z i b v j (n+t) := by
  intro s f
  simp only [List.take_add,List.drop_drop,hr,hk,h s f,g s f]

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 16384

theorem frontAll : Supported (eqRows ++ Code.baseRows) edges 0 16 :=
  ⟨by rw [prefix_len] <;> decide,by decide +kernel⟩

theorem baseAll : Supported baseData centralVars 0 2046 :=
  ⟨by rw [base_len] <;> decide,by decide +kernel⟩

theorem baseCore : Supported baseData edges 0 2028 :=
  ⟨by rw [base_len] <;> decide,by decide +kernel⟩

theorem startFirst : Supported (eqRows ++ Code.baseRows) constant 0 12 :=
  ⟨by rw [prefix_len] <;> decide,by decide +kernel⟩

theorem startLast : Supported (eqRows ++ Code.baseRows) constant 15 1 :=
  ⟨by rw [prefix_len] <;> decide,by decide +kernel⟩

theorem baseFirst : Supported baseData constant 0 1882 :=
  ⟨by rw [base_len] <;> decide,by decide +kernel⟩

theorem baseNext : Supported baseData constant 1891 119 :=
  ⟨by rw [base_len] <;> decide,by decide +kernel⟩

theorem countChecks : Supported traceRows ratesOnly 0 34 :=
  ⟨by rw [middle_len] <;> decide,by decide +kernel⟩

theorem middleChecks : Supported traceRows ratesOnly 35 120 :=
  ⟨by rw [middle_len] <;> decide,by decide +kernel⟩

theorem lastChecks : Supported traceRows ratesOnly 164 54 :=
  ⟨by rw [middle_len] <;> decide,by decide +kernel⟩

theorem endFirst : Supported traceData centralVars 0 76 :=
  ⟨by rw [trace_len] <;> decide,by decide +kernel⟩

theorem endMain : Supported traceData centralVars 77 2663 :=
  ⟨by rw [trace_len] <;> decide,by decide +kernel⟩

theorem endLast : Supported traceData centralVars 2796 343 :=
  ⟨by rw [trace_len] <;> decide,by decide +kernel⟩

theorem endRate : Supported traceData ratesOnly 2740 56 :=
  ⟨by rw [trace_len] <;> decide,by decide +kernel⟩

theorem endAmplitude : Supported traceData measured 76 1 :=
  ⟨by rw [trace_len] <;> decide,by decide +kernel⟩

#print axioms Supported.exchange
#print axioms constant_agree
#print axioms EqualPart.join
#print axioms baseFirst
#print axioms baseAll
#print axioms endMain
#print axioms endRate
#print axioms endAmplitude
end Erdos1020.Stamp.Common
