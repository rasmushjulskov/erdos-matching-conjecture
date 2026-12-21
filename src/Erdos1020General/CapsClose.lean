import Erdos1020General.CapsBridge
import Erdos1020General.CapsTable

/-! Every sharpened column table is valid for its entire range. -/

namespace Erdos1020.Slice.Traces.Pencil.Calc.Caps
open Parameters Erdos1020.Domains Moments

variable {m r : ℕ}

theorem sharpen (hm : 4 ≤ m) (hr : 3 ≤ r) (z : Region)
    (w : Valid (exactInputs m r) (choice m r)) :
    Sharpen ((m+1)*r-1) m r z (width (choice m r) z) (limit z) := by
  have hm' : 2 ≤ m := by omega
  have f := Traces.initial hm' hr rfl
  have t := star_eq f (∅ : Family ((m+1)*r-1)) (fun _ => 0)
  rw [Valid,values] at w
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    sub_pos] at w
  obtain ⟨p,q,a,b,c,d,l,s,h,i,j⟩ := w
  cases z <;> constructor <;>
    simp only [upper_eq hm' hr rfl,lower_eq hm' hr rfl,energy_eq,eLo,eHi,vHi,t,
      ← left_eq hm' hr,width,limit]
  all_goals first
    | exact p.le
    | exact q.le
    | exact a.le
    | exact b.le
    | exact c.le
    | exact d.le
    | exact Or.inl l.le
    | exact Or.inl s.le
    | exact Or.inr h.le
    | exact Or.inr i.le
    | exact Or.inr j.le

theorem checked (m : ℕ) (hr : 3 ≤ r) (z : Region) : CheckedCaps m r z := by
  intro hm
  obtain ⟨u,v⟩ := data_eq hm r z
  rw [u,v]
  exact sharpen hm hr z (verified hm hr)

theorem wire (p : Wire.Space n m r) (z : Region) (h : Wire.area m r ≠ .four) :
    (Wire.source m r).tests z (Draw.values (m+1) r z).cap
      (Draw.values (m+1) r z).variance :=
  (p.caps_iff z).mp (checked m p.hr z) h

#print axioms sharpen
#print axioms checked
#print axioms wire
end Erdos1020.Slice.Traces.Pencil.Calc.Caps
