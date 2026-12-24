import Erdos1020General.StampAtlas
import Erdos1020General.StampDeclared

/-! The concrete catalog supports exactly the column orders in the issued
sign proofs. All three archived orders have the same reader as the current
order, for every input byte array. -/
namespace Erdos1020.Stamp.Atlas
open Symbolic Erdos1020.Domains Slice Slice.Traces.Moments Dyad

theorem issued_tables : Correct catalog.issued := catalog.issued_correct rfl

theorem declared_eq : declared = catalog.issued := by
  funext a z
  cases a <;> cases z <;> rfl

theorem declared_tables : Correct declared := by
  rw [declared_eq]
  exact issued_tables

theorem exchange (a : Wire.Area) (z : Region) :
    Exchange (catalog.issued a z) (catalog.current a z) :=
  catalog.issued_current rfl a z

theorem transfer {p : Spot} {z : Region} (u : Receipt catalog.issued z p) :
    Receipt catalog.current z p := by
  intro m r hm hr e
  exact (exchange (root p.area z) z).strict (u hm hr e)

theorem identical (a : Wire.Area) (z : Region) (c : Dyad.Compiled)
    (ds : List ℕ) (den : ℕ) (caps : Array ℕ) :
    (Dyad.Table.mk (catalog.issued a z) c ds den caps).read =
      (Dyad.Table.mk (catalog.current a z) c ds den caps).read :=
  catalog.issued_read rfl a z c ds den caps

theorem declared_transfer {p : Spot} {z : Region} (u : Receipt declared z p) :
    Receipt catalog.current z p := by
  rw [declared_eq] at u
  intro m r hm hr e
  exact transfer (p := p) (z := z) u hm hr e

def currentTable (t : Dyad.Table) (p : Spot) (z : Region) : Dyad.Table :=
  { t with layout := catalog.current (root p.area z) z }

theorem receipt_read {t : Dyad.Table} {p : Spot} {z : Region}
    (h : t.layout = declared (root p.area z) z) :
    t.read = (currentTable t p z).read := by
  rw [declared_eq] at h
  obtain ⟨b,c,ds,den,caps⟩ := t
  change b = _ at h
  subst b
  exact identical (root p.area z) z c ds den caps

theorem receipt_passes {t : Dyad.Table} {p : Spot} {z : Region} {w : ByteArray}
    (h : t.layout = declared (root p.area z) z)
    (s : (t.read p w).passes = true) :
    ((currentTable t p z).read p w).passes = true := by
  rw [← receipt_read h]
  exact s

#print axioms declared_transfer
#print axioms receipt_read
#print axioms receipt_passes
#print axioms issued_tables
#print axioms declared_eq
#print axioms declared_tables
#print axioms exchange
#print axioms transfer
#print axioms identical
end Erdos1020.Stamp.Atlas
