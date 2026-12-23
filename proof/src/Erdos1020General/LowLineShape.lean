import Erdos1020General.LowLineData
import Erdos1020General.StampSaved
import Erdos1020General.SymbolWeights
import Erdos1020General.SymbolGates

/-! The shared tables agree with the frozen layout. Each coefficient is the value
of one linear form times one inverse denominator, at every point. -/

namespace Erdos1020.LowLine
open Symbolic Stamp.Archive Slice.SignWitness.Replay
set_option Elab.async false
set_option maxRecDepth 100000

/-- The value of the power with index `k`. -/
noncomputable def place (s : Point) (k : ℕ) : ℝ := (monomial (Low.numerPow k)).atPoint s
def degree (k : ℕ) : ℕ :=
  let d := monomial (Low.numerPow k); d.m+(d.r+(d.b+(d.B+(d.bt+(d.Bt+d.g)))))

namespace Form

def terms : Form → List (ℕ×ℤ)
  | nil => []
  | pos k c l => (k,(c:ℤ))::l.terms
  | neg k c l => (k,-(c:ℤ))::l.terms

def closed : Form → Bool
  | nil => true
  | pos k _ l => Nat.blt k 1490 && l.closed
  | neg k _ l => Nat.blt k 1490 && l.closed

theorem closed_ok : ∀ {l : Form}, l.closed = true → l.Within 1490
  | nil,_ => trivial
  | pos k c l,h => by
    simp only [closed,Bool.and_eq_true,Nat.blt_eq] at h; exact ⟨h.1,closed_ok h.2⟩
  | neg k c l,h => by
    simp only [closed,Bool.and_eq_true,Nat.blt_eq] at h; exact ⟨h.1,closed_ok h.2⟩

/-- The terms are the entries `j` to `j+n-1` of a packed stream. -/
noncomputable def agrees (f : ℕ → ℕ) (l : Form) : ℕ → ℕ → Bool :=
  Form.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ n => Nat.beq n 0)
    (fun k c _ go j n => Nat.blt k 1490 && Nat.beq (f j) (k+65536*(2*c)) && Nat.blt 0 n &&
      force (j+1) fun j => force (n-1) fun n => go j n)
    (fun k c _ go j n => Nat.blt k 1490 && Nat.beq (f j) (k+65536*(2*c+1)) && Nat.blt 0 n &&
      force (j+1) fun j => force (n-1) fun n => go j n) l

theorem agrees_ok {f : ℕ → ℕ} : ∀ {l : Form} {j n : ℕ}, l.agrees f j n = true →
    part j n (fun i => term (f i)) = l.terms ∧ l.Within 1490
  | nil,j,n,h => by
    have : n = 0 := Nat.eq_of_beq_eq_true h
    subst this; exact ⟨rfl,trivial⟩
  | pos k c l,j,n,h => by
    have h : (Nat.blt k 1490 && Nat.beq (f j) (k+65536*(2*c)) && Nat.blt 0 n &&
      force (j+1) fun j => force (n-1) fun n => l.agrees f j n) = true := h
    simp only [force_eq,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3.ne'
    obtain ⟨e,w⟩ := agrees_ok h4
    refine ⟨?_,h1,w⟩
    rw [Nat.succ_sub_one] at e
    have a : (k+65536*(2*c))%65536 = k := by omega
    have b : (k+65536*(2*c))/65536 = 2*c := by omega
    have u : term (f j) = (k,signed (2*c)) := by 
      rw [h2]; exact Prod.ext a (congrArg signed ((Nat.shiftRight_eq_div_pow _ 16).trans b))
    rw [part_cons,e,terms,u]
    rw [signed,ite_eq_left (by omega),show 2*c/2 = c by omega]
  | neg k c l,j,n,h => by
    have h : (Nat.blt k 1490 && Nat.beq (f j) (k+65536*(2*c+1)) && Nat.blt 0 n &&
      force (j+1) fun j => force (n-1) fun n => l.agrees f j n) = true := h
    simp only [force_eq,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3.ne'
    obtain ⟨e,w⟩ := agrees_ok h4
    refine ⟨?_,h1,w⟩
    rw [Nat.succ_sub_one] at e
    have a : (k+65536*(2*c+1))%65536 = k := by omega
    have b : (k+65536*(2*c+1))/65536 = 2*c+1 := by omega
    have u : term (f j) = (k,signed (2*c+1)) := by 
      rw [h2]; exact Prod.ext a (congrArg signed ((Nat.shiftRight_eq_div_pow _ 16).trans b))
    rw [part_cons,e,terms,u]
    rw [signed,ite_eq_right (by omega),show (2*c+1)/2 = c by omega]

theorem eval_terms (s : Point) (u : ℕ → Power) (hu : ∀ k < 1490, u k = monomial (Low.numerPow k)) :
    ∀ l : Form, l.Within 1490 → P.eval s (l.terms.map fun (j,v) => (u j,v)) = l.value (place s)
  | nil,_ => by simp [terms,value]
  | pos k c l,w => by
    have := eval_terms s u hu l w.2
    simp only [P.eval,val,terms,List.map_cons,List.sum_cons,value,place] at this ⊢
    rw [this,hu k w.1]; push_cast; ring
  | neg k c l,w => by
    have := eval_terms s u hu l w.2
    simp only [P.eval,val,terms,List.map_cons,List.sum_cons,value,place] at this ⊢
    rw [this,hu k w.1]; push_cast; ring

end Form

/-- The numerator of coefficient `i` and the polynomial of gate `j`. -/
noncomputable def form (i : ℕ) : Form := Form.unpack (formSize i) (formWord i)
noncomputable def gate (j : ℕ) : Form := Form.unpack (gateSize j) (gateWord j)

/-- The list of gates in row `q`. -/
def rowList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, q => Bool.rec (rowHead q :: rowList f (rowTail q)) [] (Nat.beq (rowSize q) 0)

noncomputable def formOk (i : ℕ) : Bool := force (Low.numerRowsRuns i) fun x =>
  (form i).agrees Low.numerRowsItems (x >>> 16) (x%65536)

def sameList : List ℕ → List ℕ → Bool
  | [], [] => true
  | a::l, b::r => Nat.beq a b && sameList l r
  | _, _ => false

theorem sameList_ok : ∀ {l r : List ℕ}, sameList l r = true → l = r
  | [],[],_ => rfl
  | a::l,b::r,h => by
    simp only [sameList,Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1,sameList_ok h.2]
  | [],_::_,h => by simp [sameList] at h
  | _::_,[],h => by simp [sameList] at h

def divOk (i : ℕ) : Bool :=
  Nat.blt (rowOf i) 514 && sameList (rowList 16 (rowOf i)) (Low.divs i)

/-- Row `q` extends its tail by one gate that is in use. -/
def rowShape (q : ℕ) : Bool :=
  Nat.beq (rowSize q) 0 || (Nat.blt (rowTail q) q && Nat.beq (rowSize q) (rowSize (rowTail q)+1) &&
    Nat.blt (rowSize q) 17 && Nat.blt (rowHead q) 60 && Nat.blt 0 (gateSize (rowHead q)))

/-- An unused gate has no terms. -/
noncomputable def gateShape (j : ℕ) : Bool := Nat.beq (gateSize j) 0 ||
  ((gate j).closed && decide (entry (reversed Gate.bank) j =
    (gate j).terms.map fun (k,v) => (monomial (Low.numerPow k),v)))

/-- Every power is one, a variable, or the product of an earlier power and a variable. -/
def powerShape (k : ℕ) : Bool :=
  if (List.range 6).any fun j => Nat.beq (first j) k then true else
    decide (monomial (Low.numerPow k) =
      (monomial (Low.numerPow (before k))).join (monomial (Low.numerPow (single k)))) &&
    (Nat.blt (before k) 1490 && Nat.beq (degree k) (degree (before k)+1) &&
      Nat.ble (degree k) 24 && (List.range 5).any fun j => Nat.beq (first (j+1)) (single k))

end Erdos1020.LowLine
