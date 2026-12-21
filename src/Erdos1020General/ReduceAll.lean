import Erdos1020General.ReduceInsert

/-! The substitutions leave the true table fixed. The remaining tests use only real coordinates. -/

open Finset EMC EMC.Spec
noncomputable section
namespace Erdos1020.Slice.Traces.Moments
open Draw Sampling
variable {n m r : ℕ} {M T : Row n} {G : Family n} {H : Row n → ℝ}

open Erdos1020.Domains
variable {u : Setup n m r} {z : Region}

open Certificate

/-- A lookup passes from right to left through the substitutions. For example,
the lower field first calls an upper field, then that field calls raw moments.
The final sorting step absorbs zero powers introduced by a restoration. -/
def Book.reduced (v : Book n m r) :=
  v.simplified.sorted.restore.project.rebased.binnedLift.resampled.upperFields.sorted.lowerFields.rebased.projected.sorted

theorem Admissible.reduced (h : Admissible u z) : u.book.reduced = u.book := by
  rw [Book.reduced,h.simplified,sorted_eq,h.restore,h.project,rebased_eq,h.binnedLift,
    h.resampled,h.upperFields,sorted_eq,h.lowerFields,rebased_eq,h.projected,sorted_eq]

def ArithmeticAgreement (m r : ℕ) (z : Region) (a : ArrayAt m z) :=
  ∀ v : Book ((m+1)*r-1) m r,
    Align (readAt (scores a (fun i => v.column z i.val))) 0 (v.reduced.rows z)

theorem ArithmeticAgreement.formula {a : ArrayAt m z} (e : ArithmeticAgreement m r z a) :
    Formula m r z a := by
  intro u h
  have t := e u.book
  rw [h.reduced] at t
  exact t

theorem ArithmeticAgreement.signed {a : ArrayAt m z} (e : ArithmeticAgreement m r z a)
    (d : SignData m r z a) : Signed z (m+1) r :=
  e.formula.signed d

def Numeric (z : Region) (k r : ℕ) :=
  ∃ a : ArrayAt (k-1) z, ArithmeticAgreement (k-1) r z a ∧ Nonempty (SignData (k-1) r z a)

theorem Numeric.signed {k : ℕ} (e : Numeric z k r) : Signed z k r := by
  obtain ⟨a,h,d⟩ := e
  exact ⟨a,h.formula.laws,d⟩

theorem mesh_transfer {P Q : ℕ → ℕ → Prop} (f : ∀ i j, P i j → Q i j)
    {d : Mesh} {b : Box} (h : d.each P b) : d.each Q b := by
  induction d generalizing b with
  | leaf => exact fun k r hk hr hb => f _ _ (h k r hk hr hb)
  | x a l r i j | y a l r i j =>
    obtain ⟨p,q⟩ := h
    exact ⟨i p,j q⟩

theorem claims_transfer {P Q : ℕ → ℕ → Prop} (f : ∀ i j, P i j → Q i j) {p : Plan}
    (h : Claims P p) : Claims Q p := by
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨fun k r hk tk hr tr => f _ _ (a k r hk tk hr tr),
    fun t ht r hr => f _ _ (b t ht r hr),
    fun i s v t ht r hr => f _ _ (c i s v t ht r hr),
    fun i s v t ht r hr => f _ _ (d i s v t ht r hr),mesh_transfer f e⟩

/-- The two remaining inputs for each piece are an identity of polynomials
in formal moment variables and the sign calculation with its enclosures. -/
structure NumericPacket : Prop where
  main : ∀ z, Claims (Numeric z) (plan z)
  three : ∀ z, ThreeClaims (Numeric z 3) (Domains.tri z)

theorem NumericPacket.packet (w : NumericPacket) : Packet where
  main z := claims_transfer (fun _ _ h => Numeric.signed h) (w.main z)
  three z := ⟨fun r a b => ((w.three z).grid r a b).signed,
    fun t ht r hr => ((w.three z).line t ht r hr).signed⟩

theorem NumericPacket.sizes (w : NumericPacket) (n r k : ℕ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    f n r k = if n < k*r then n.choose r else emcBound n r k :=
  w.packet.sizes n r k hr hk

theorem NumericPacket.equality (w : NumericPacket) {k : ℕ} (hk : 3 ≤ k)
    (hr : 1 ≤ r) (pop : k*r ≤ n) :
    ∀ F : Family n, (∀ X ∈ F, X.card = r) → ¬ F.HasHypergraphMatching k →
      F.card = f n r k → Rigidity.Model k r F :=
  w.packet.equality hk hr pop

#print axioms Admissible.reduced
#print axioms ArithmeticAgreement.formula
#print axioms ArithmeticAgreement.signed
#print axioms NumericPacket.packet
#print axioms NumericPacket.sizes
#print axioms NumericPacket.equality
end Erdos1020.Slice.Traces.Moments
