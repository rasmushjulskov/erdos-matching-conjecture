import Erdos1020General.SignWitnessDyadGram

/-! A byte stream with a one-byte prefix and little-endian 64-bit words.
Reading an entry by its word index saves eight separate indexed lookups
in the kernel. The formula agrees even at an out-of-range word. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad

def encoded (ratio : ℕ) (w : Stream) (i : ℕ) :=
  if i = 0 then ratio else (w ((i-1)/8) / 256^((i-1)%8)) % 256

def data (ratio n : ℕ) (w : Stream) := bytes (1+8*n) (encoded ratio w)

theorem data_size (ratio n : ℕ) (w : Stream) : (data ratio n w).size = 1+8*n :=
  byte_size _ _

theorem byte_zero {ratio : ℕ} (h : ratio < 256) (n : ℕ) (w : Stream) :
    Binary.byte (data ratio n w) 0 = ratio := by
  rw [data,byte_eq,octet,ite_eq_left (by omega),encoded,ite_eq_left rfl,Nat.mod_eq_of_lt h]

theorem byte_at (ratio n : ℕ) (w : Stream) (k i : ℕ) (hi : i < 8) :
    Binary.byte (data ratio n w) (1+8*k+i) = (get n w 0 k / 256^i) % 256 := by
  have q : (1+8*k+i-1)/8 = k := by omega
  have r : (1+8*k+i-1)%8 = i := by omega
  rw [data,byte_eq,octet,get]
  by_cases hk : k < n
  · rw [ite_eq_left (by omega),ite_eq_left hk,encoded,ite_eq_right (by omega),q,r,Nat.mod_mod]
  · rw [ite_eq_right (by omega),ite_eq_right hk,Nat.zero_div,Nat.zero_mod]

theorem mantissa_eq (ratio n : ℕ) (w : Stream) (k : ℕ) :
    Binary.mantissa (data ratio n w) (1+8*k) = get n w 0 k % 2^52 := by
  have h : Binary.byte (data ratio n w) (1+8*k) = get n w 0 k % 256 := by
    simpa using byte_at ratio n w k 0 (by decide)
  rw [Binary.mantissa,h,byte_at ratio n w k 1 (by decide),
    byte_at ratio n w k 2 (by decide),byte_at ratio n w k 3 (by decide),
    byte_at ratio n w k 4 (by decide),byte_at ratio n w k 5 (by decide),
    byte_at ratio n w k 6 (by decide)]
  have lo (x : ℕ) : x % 256 % 16 = x % 16 := Nat.mod_mul_left_mod x 16 16
  rw [lo]
  change _ = get n w 0 k % (256*(256*(256*(256*(256*(256*16))))))
  simp only [Nat.mod_mul,Nat.div_div_eq_div_mul]
  rfl

/-- This is integer decoding with the original scale, including rounding
to even. No floating-point operation enters the check. -/
def integer (w : Stream) (k x b scale : ℕ) : ℤ :=
  let word := w k
  let m := word / 256^7 % 256
  let e := (word / 256^6 % 256)/16 + 16*(m%128)
  let v := word % 2^52 + if e = 0 then 0 else 2^52
  let n := v*scale
  let p := max e 1 + b
  let q := 1075 + 4*x
  let ans := if p < q then Binary.rounded n (q-p) else n <<< (p-q)
  if m < 128 then ans else -(ans:ℤ)

theorem integer_eq (ratio n : ℕ) (w : Stream) (k x b scale : ℕ) :
    Binary.integer (data ratio n w) k x b scale = integer (get n w 0) k x b scale := by
  unfold Binary.integer integer
  simp only [mantissa_eq,byte_at ratio n w k 6 (by decide),byte_at ratio n w k 7 (by decide)]

#print axioms data_size
#print axioms byte_zero
#print axioms byte_at
#print axioms mantissa_eq
#print axioms integer_eq
end Erdos1020.Slice.SignWitness.Replay.Series
