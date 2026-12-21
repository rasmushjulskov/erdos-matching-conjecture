import Erdos1020General.DyadAxis
import Erdos1020General.DyadExclude

/-! Choose the normalized site for each computed piece and enclose all seven inputs. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

open Erdos1020.Domains Slice.Parameters
noncomputable section

def pointSite : Site ⟨1,0⟩ :=
  ⟨0,0,by norm_num,by norm_num,Or.inl rfl⟩

def lineSite (x : ℝ) (h : |x| ≤ 1) : Site ⟨1,10⟩ :=
  ⟨x,0,h,by norm_num,Or.inl rfl⟩

def boxSite (x y : ℝ) (u : |x| ≤ 1) (v : |y| ≤ 1) : Site ⟨15,6⟩ :=
  ⟨x,y,u,v,by decide⟩

theorem single (h : |x| ≤ 1) : (lineSite x h).mon 1 = x := by
  norm_num [Site.mon,lineSite]

theorem first (a : |x| ≤ 1) (b : |y| ≤ 1) : (boxSite x y a b).mon 15 = x := by
  norm_num [Site.mon,boxSite]

theorem second (a : |x| ≤ 1) (b : |y| ≤ 1) : (boxSite x y a b).mon 1 = y := by
  norm_num [Site.mon,boxSite]

theorem input_law : InputLaw := by
  intro p m r hm hr h
  refine ⟨h.area,?_⟩
  cases p with
  | fixed a b =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨pointSite,Make.ok_fixed pointSite hm hr⟩
  | horizontal j s =>
    obtain ⟨_,rfl,u⟩ := h
    obtain ⟨x,v,w⟩ := Span.normalized u (by omega)
    exact ⟨lineSite x v,Make.ok_lineX hm hr (w.encloses (single v))⟩
  | vertical j s =>
    obtain ⟨_,rfl,u⟩ := h
    obtain ⟨x,v,w⟩ := Span.normalized u (by omega)
    exact ⟨lineSite x v,Make.ok_lineY hm hr (w.encloses (single v))⟩
  | corner a b =>
    obtain ⟨u,v,hx,hy⟩ := h
    obtain ⟨x,f,s⟩ := Span.normalized hx (by omega)
    obtain ⟨y,k,t⟩ := Span.normalized hy (by omega)
    exact ⟨boxSite x y f k,Make.ok_corner u v
      (s.encloses (first f k)) (t.encloses (second f k))⟩

end

#print axioms single
#print axioms first
#print axioms second
#print axioms input_law
end Erdos1020.Dyad
