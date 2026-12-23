import Erdos1020General.SignWitnessDyadFinal
import Erdos1020General.SignWitnessPack

/-! Compact literal definitions for the actual inputs to Table.read. -/

namespace Erdos1020.Slice.SignWitness.Replay
open Erdos1020.Dyad Erdos1020.Symbolic

def signed (a : ℕ) : ℤ := if a%2 = 0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)

def pair (n : ℕ) : ℕ × ℕ := (n%65536,n >>> 16)

def monomial (x : ℕ) : Power :=
  ⟨x%256,(x >>> 8)%256,(x >>> 16)%256,(x >>> 24)%256,(x >>> 32)%256,
    (x >>> 40)%256,x >>> 48⟩

def bunch (r : Stream) (x : ℕ) : Bunch :=
  ⟨(x >>> 16)%65536,part (x >>> 32) (x%65536) r⟩

def block {α : Type} (f : ℕ → α) (x : ℕ) := part (x >>> 16) (x%65536) f

def term (x : ℕ) : ℕ × ℤ := (x%65536,signed (x >>> 16))

def unpack (n x : ℕ) : Packed := ⟨signed (x >>> n),x % (1 <<< n)⟩
def entry (m n x : ℕ) : Ball := ⟨unpack n (x >>> m),x % (1 <<< m),true⟩

def sameInputs (a b : Inputs) :=
  sameBall a.x b.x && sameBall a.y b.y && sameBall a.b b.b && sameBall a.B b.B &&
    sameBall a.bt b.bt && sameBall a.Bt b.Bt && sameBall a.gap b.gap

theorem inputs_eq {a b : Inputs} (h : sameInputs a b = true) : a = b := by
  cases a; cases b
  simp only [sameInputs,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨x,y⟩,l⟩,u⟩,p⟩,q⟩,t⟩ := h
  rw [ball_eq x,ball_eq y,ball_eq l,ball_eq u,ball_eq p,ball_eq q,ball_eq t]

theorem size_mismatch {a : ByteArray} {p : Spot} {t : Erdos1020.Dyad.Table}
    (h : a.size ≠ Binary.extent p t.ds) : (t.read p a).passes = false := by
  simp only [Table.read,ite_eq_right h]
  rfl

#print axioms inputs_eq
#print axioms size_mismatch
end Erdos1020.Slice.SignWitness.Replay
