import Erdos1020General.RuleFactor

/-! The pair sum may occur as a feature even when it cannot weight a positive measure. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

abbrev Probe := Bool × List ℕ

def unpricedList : Fin 6 → Probe :=
  ![(false,[]),(false,[1]),(true,[]),(false,[2]),(false,[1,1]),(true,[1])]
def pricedList : Fin 3 → Probe := ![(false,[]),(false,[1]),(true,[])]
def extraList : Fin 2 → List ℕ := ![[],[1]]
def capList : Fin 4 → Edge := ![.gapSq,.high,.low,.mix]

def edgeType : Bool → Bool → Edge
  | false, false => .one
  | true, true => .sumSq
  | _, _ => .sum

def features (u : Setup n m r) (s : Probe) : Kernel n :=
  fun X i j => monomial u.c s.2 X * if s.1 then u.c i + u.c j else 1

theorem features_sym (u : Setup n m r) (s : Probe) : Sym (features u s) := by
  intro X i j
  simp only [features,add_comm (u.c i)]

theorem cap_allowed (i : Fin 4) : (capList i).allowed := by
  fin_cases i <;> trivial

theorem Admissible.feature_entry (h : Admissible u z) (t : Bool) (x y : Probe) :
    u.book.edge z t (x.2++y.2) (edgeType x.1 y.1) =
      avg (space r (Fin n)) fun X =>
        (∑ i ∈ X, ∑ j ∈ X, u.factor t X * flux u.H u.c X i j *
          Edge.one.kernel u z X i j * (features u x X i j * features u y X i j)) / r := by
  have hr := h.frame.hr
  rw [h.edge,flow_pair _ _ _ (by omega)]
  refine avg_congr fun X _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mono_append]
  rcases x with ⟨a,p⟩
  rcases y with ⟨b,q⟩
  cases a <;> cases b <;>
    simp only [edgeType,features,Edge.eval,Edge.kernel,Bool.false_eq_true,↓reduceIte] <;> ring

theorem Admissible.cap_entry (h : Admissible u z) (t : Bool) (x y : List ℕ) (k : Edge) :
    u.book.edge z t (x++y) k =
      avg (space r (Fin n)) fun X =>
        (∑ i ∈ X, ∑ j ∈ X, u.factor t X * flux u.H u.c X i j *
          k.kernel u z X i j * (monomial u.c x X * monomial u.c y X)) / r := by
  have hr := h.frame.hr
  rw [h.edge,flow_pair _ _ _ (by omega)]
  refine avg_congr fun X _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mono_append,Edge.kernel]
  ring

variable {ι : Type*} [Fintype ι]

def Book.featureMatrix (v : Book n m r) (z : Region) (t : Bool) (F : ι → Probe) (i j : ι) :=
  v.edge z t ((F i).2++(F j).2) (edgeType (F i).1 (F j).1)

def Book.capMatrix (v : Book n m r) (z : Region) (t : Bool) (k : Edge)
    (F : ι → List ℕ) (i j : ι) := v.edge z t (F i++F j) k

theorem Admissible.feature_matrix (h : Admissible u z) (t : Bool) (F : ι → Probe) :
    Positive (u.book.featureMatrix z t F) := by
  have a := h.edge_sign .one trivial t (fun i => features u (F i))
    (fun i => features_sym _ _)
  unfold Book.featureMatrix
  simp_rw [h.feature_entry]
  exact a

theorem Admissible.cap_matrix (h : Admissible u z) (t : Bool) (k : Edge)
    (hk : k.allowed) (F : ι → List ℕ) : Positive (u.book.capMatrix z t k F) := by
  have a := h.edge_sign k hk t (fun i X _ _ => monomial u.c (F i) X) (fun _ _ _ _ => rfl)
  unfold Book.capMatrix
  simp_rw [h.cap_entry]
  exact a

theorem Admissible.cap_scalar (h : Admissible u z) (k : Edge) (hk : k.allowed) :
    0 ≤ u.book.edge z true [] k := by
  have a := h.cap_matrix true k hk (fun _ : Fin 1 => []) (fun _ => 1)
  simpa [form,Book.capMatrix] using a

theorem Admissible.boundaries (h : Admissible u z) :
    Positive (u.book.featureMatrix z false unpricedList) ∧
    (∀ i, Positive (u.book.capMatrix z false (capList i) extraList)) ∧
    Positive (u.book.featureMatrix z true pricedList) ∧
    ∀ i, 0 ≤ u.book.edge z true [] (capList i) :=
  ⟨h.feature_matrix _ _,fun i => h.cap_matrix _ _ (cap_allowed i) _,
    h.feature_matrix _ _,fun i => h.cap_scalar _ (cap_allowed i)⟩

#print axioms Admissible.feature_matrix
#print axioms Admissible.cap_matrix
#print axioms Admissible.cap_scalar
#print axioms Admissible.boundaries
end Erdos1020.Slice.Traces.Moments
