import Erdos1020General.CertStrip

/-! A sequence of full vertical and horizontal cuts recovers the
rectangular cover. The closed children always cover the parent.
Bounds for x and y are on 1/(k-1) and 1/r respectively. -/

namespace Erdos1020.Domains

structure Box where
  x0 : Fraction
  x1 : Fraction
  y0 : Fraction
  y1 : Fraction

def Box.holds (b : Box) (m r : ℕ) :=
  b.x0.below m ∧ b.x1.above m ∧ b.y0.below r ∧ b.y1.above r

def corner : Box := ⟨⟨0,1⟩,⟨1,24⟩,⟨0,1⟩,⟨1,24⟩⟩

theorem in_corner {k r : ℕ} (hk : 25 ≤ k) (hr : 24 ≤ r) : corner.holds (k-1) r := by
  simp only [Box.holds,corner,Fraction.below,Fraction.above,Nat.zero_mul,Nat.one_mul]
  omega

inductive Mesh where
  | leaf
  | x (cut : Fraction) (lo hi : Mesh)
  | y (cut : Fraction) (lo hi : Mesh)

namespace Mesh
def size : Mesh → ℕ
  | leaf => 1
  | x _ l h | y _ l h => size l + size h

def valid : Mesh → Bool
  | leaf => true
  | x a l h | y a l h => decide (0 < a.den) && valid l && valid h

def each (P : ℕ → ℕ → Prop) : Mesh → Box → Prop
  | leaf, b => ∀ k r, 25 ≤ k → 24 ≤ r → b.holds (k-1) r → P k r
  | x a l h, b => each P l {b with x1 := a} ∧ each P h {b with x0 := a}
  | y a l h, b => each P l {b with y1 := a} ∧ each P h {b with y0 := a}

theorem cover {P : ℕ → ℕ → Prop} {d : Mesh} {b : Box} {k r : ℕ}
    (hd : each P d b) (hk : 25 ≤ k) (hr : 24 ≤ r) (hb : b.holds (k-1) r) : P k r := by
  induction d generalizing b with
  | leaf => exact hd k r hk hr hb
  | x a l h il ih =>
    obtain ⟨left,right⟩ := hd
    obtain ⟨x0,x1,y0,y1⟩ := hb
    rcases Nat.le_total a.den (a.num*(k-1)) with le | le
    · exact il left ⟨x0,le,y0,y1⟩
    exact ih right ⟨le,x1,y0,y1⟩
  | y a l h il ih =>
    obtain ⟨left,right⟩ := hd
    obtain ⟨x0,x1,y0,y1⟩ := hb
    rcases Nat.le_total a.den (a.num*r) with le | le
    · exact il left ⟨x0,x1,y0,le⟩
    exact ih right ⟨x0,x1,le,y1⟩

end Mesh

structure Plan where
  four : List Segment
  varyingRows : List (List Segment)
  varyingRank : List (List Segment)
  mesh : Mesh

def Plan.valid (p : Plan) : Bool :=
  Domains.valid 24 p.four && strips 24 21 p.varyingRows &&
    strips 24 20 p.varyingRank && p.mesh.valid

def Plan.size (p : Plan) : ℕ :=
  21*21 + p.four.length + (p.varyingRows.map List.length).sum +
    (p.varyingRank.map List.length).sum + p.mesh.size

def Claims (P : ℕ → ℕ → Prop) (p : Plan) :=
  (∀ k r, 4 ≤ k → k ≤ 24 → 3 ≤ r → r ≤ 23 → P k r) ∧
  (∀ t ∈ p.four, ∀ n : ℕ, t.holds n → P 4 n) ∧
  EachLine (fun r m => P (m+1) r) 3 p.varyingRows ∧
  EachLine P 5 p.varyingRank ∧
  Mesh.each P p.mesh corner

theorem Plan.covers {p : Plan} {P : ℕ → ℕ → Prop} (hp : p.valid = true)
    (test : Claims P p) (k r : ℕ) (hk : 4 ≤ k) (hr : 3 ≤ r) : P k r := by
  simp only [Plan.valid,Bool.and_eq_true] at hp
  obtain ⟨g,f,x,y,c⟩ := test
  by_cases a : k ≤ 24
  · by_cases b : r ≤ 23
    · exact g k r hk a hr b
    have big : 24 ≤ r := by omega
    by_cases he : k = 4
    · subst k
      obtain ⟨t,mem,hit⟩ := reaches hp.1.1.1 big
      exact f t mem r hit
    exact all_strips hp.1.2 y (by omega) (by omega) big
  have large : 25 ≤ k := by omega
  by_cases b : r ≤ 23
  · have e := all_strips hp.1.1.2 x hr (by omega) (by omega : 24 ≤ k-1)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using e
  have big : 24 ≤ r := by omega
  exact Mesh.cover c large big (in_corner large big)

#print axioms Mesh.cover
#print axioms Plan.covers
end Erdos1020.Domains
