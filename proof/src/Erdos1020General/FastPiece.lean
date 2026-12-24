import Erdos1020General.FastAgree

/-! Concatenate verified intervals without recomputing the lists of row tickets. -/

namespace Erdos1020.Pocket.Fast

open Erdos1020.Domains Symbolic Slice Slice.Traces.Moments Slice.Traces.Moments.Code
variable {K α β : Type} {n m k i j r d o : ℕ} {z : Region}

def Accounts (m r : ℕ) (z : Region) (D : ℕ) (a : Source) (i n c : ℕ) : Prop :=
  ∃ l : Batch, Ready m r z D a i l ∧ l.length = n ∧ mass l = c

theorem Accounts.of_piece {l : Batch} {D c : ℕ} {a : Source}
    (d : delivers m r z D i l) (f : fits a i l = true)
    (len : l.length = n) (count : mass l = c) : Accounts m r z D a i n c :=
  ⟨l,⟨d,f⟩,len,count⟩

theorem Accounts.join {D c b : ℕ} {a : Source}
    (u : Accounts m r z D a i n c) (v : Accounts m r z D a j d b)
    (e : i+n = j) : Accounts m r z D a i (n+d) (c+b) := by
  obtain ⟨l,ok,h,p⟩ := u
  obtain ⟨t,tok,g,q⟩ := v
  refine ⟨l++t,ok.join tok (h.symm ▸ e),by rw [List.length_append,h,g],?_⟩
  rw [← p,← q]
  simp [mass]

theorem Accounts.agreement {D c : ℕ} {a : Source}
    (h : Accounts m r z D a 0 n c) (hm : 2 ≤ m) (hr : 3 ≤ r)
    (len : n = height (m+1) z) (count : c = (unpack a).length) (b : a.length = width z) :
    ArithmeticAgreement m r z (array D a m z) := by
  obtain ⟨l,u,g,p⟩ := h
  exact u.agreement hm hr (g.trans len) (p.trans count) b

#print axioms Accounts.of_piece
#print axioms Accounts.join
#print axioms Accounts.agreement
end Erdos1020.Pocket.Fast
