import Erdos1020General.LowLineAgree

/-! The tables of one line. Finitely many integer checks bound the error of
every graph coefficient at every point of the line. -/

namespace Erdos1020.LowLine
open Symbolic Stamp.Archive Slice.SignWitness.Replay

/-- Words and small numbers of one line. -/
structure Table where
  Z : Frame
  T : ℕ → ℕ             -- powers
  I : ℕ → ℕ             -- inverse gates
  D : ℕ → ℕ             -- inverse denominators
  A : ℕ → ℕ             -- coefficients
  two : ℕ               -- twice the bias
  unit : ℕ              -- the word of one
  r : ℕ                 -- remainder allowed in the powers
  rg : ℕ                -- remainder allowed in the gates and denominators
  t : ℕ                 -- error of a power
  ig : ℕ → ℕ            -- errors and bounds of the inverse gates
  iv : ℕ → ℕ
  dg : ℕ → ℕ            -- errors and bounds of the inverse denominators
  dv : ℕ → ℕ
  ra : ℕ                -- remainder allowed in the coefficients
  ag : ℕ → ℕ            -- errors of the coefficients

namespace Table
variable (L : Table)

/-- Checks on constants. A variable has error at most `u`, a power of degree `d` at most `d(2u+1)`. -/
noncomputable def headOk (u : ℕ) : Bool :=
  L.Z.ok && Nat.ble 40 L.Z.j && Nat.beq L.two (2*L.Z.bias) && Nat.beq L.unit (L.Z.unit+L.Z.bias) &&
  L.Z.small L.unit && Nat.beq (L.T (first 0)) L.unit && Nat.ble L.r u &&
  Nat.ble (24*(2*u+1)) L.t && Nat.ble (L.t*u) (2^L.Z.p) && Nat.ble (L.r*2^L.Z.n) L.Z.s2 &&
  Nat.ble (L.rg*2^L.Z.n) L.Z.s2 && Nat.ble (L.ra*2^L.Z.n) L.Z.s2 && Nat.ble (64*2^L.Z.p*2^L.Z.n) L.Z.s2

noncomputable def powerOk (k : ℕ) : Bool :=
  force (L.T k) fun z => Nat.ble z L.two && Bool.rec
    (L.Z.powerOk L.r L.two (L.T (before k)) (L.T (single k)) z) true
      ((List.range 6).any fun j => Nat.beq (first j) k)

noncomputable def gateOk (j : ℕ) : Bool := Nat.beq (gateSize j) 0 ||
  (Nat.ble (L.iv j) 64 && L.Z.gateOk L.T L.two L.rg L.t L.unit (gate j) (L.I j) (L.iv j) (L.ig j))

noncomputable def rowOk (q : ℕ) : Bool :=
  Bool.rec
    (force (rowHead q) fun h => force (rowTail q) fun e => Nat.ble (L.dv q) 64 &&
      Nat.ble (L.dg q) (2^L.Z.p) &&
      L.Z.rowOk L.rg (L.I h) (L.iv h) (L.ig h) (L.D e) (L.dv e) (L.dg e) (L.D q) (L.dv q) (L.dg q))
    (Nat.beq (L.D q) L.unit && Nat.ble 1 (L.dv q) && Nat.ble (L.dg q) (2^L.Z.p))
    (Nat.beq (rowSize q) 0)

noncomputable def coefOk (i : ℕ) : Bool := force (rowOf i) fun q =>
  L.Z.coefOk L.T L.two L.ra L.t (form i) (L.D q) (L.dv q) (L.dg q) (L.A i) (L.ag i)

/-- All integer checks of a line that do not involve the weights. -/
structure Good (u : ℕ) : Prop where
  head : L.headOk u = true
  powers : every L.powerOk 0 1490 = true
  gates : every L.gateOk 0 60 = true
  rows : every L.rowOk 0 514 = true
  coefs : every L.coefOk 0 1105 = true

/-- The facts in `headOk`. -/
structure Head (u : ℕ) : Prop where
  ok : Frame.Ok L.Z
  j40 : 40 ≤ L.Z.j
  two : L.two = 2*L.Z.bias
  unit : Nat.beq L.unit (L.Z.unit+L.Z.bias) = true
  small : L.Z.small L.unit = true
  zero : L.T (first 0) = L.unit
  r : L.r ≤ u
  t : 24*(2*u+1) ≤ L.t
  tu : L.t*u ≤ 2^L.Z.p
  r2 : L.r*2^L.Z.n ≤ L.Z.s2
  rg : L.rg*2^L.Z.n ≤ L.Z.s2
  ra : L.ra*2^L.Z.n ≤ L.Z.s2
  v : 64*2^L.Z.p*2^L.Z.n ≤ L.Z.s2

variable {L} {u : ℕ} {s : ℝ} {pt : Point}

theorem head_ok (h : L.headOk u = true) : Head L u := by
  simp only [headOk,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩ := h
  exact ⟨Frame.ok_iff h1,h2,Nat.beq_eq.mp h3,h4,h5,Nat.beq_eq.mp h6,h7,h8,h9,h10,h11,h12,h13⟩

theorem first_degree : ∀ j < 5, degree (first (j+1)) = 1 := by decide +kernel

/-- Induction over the degree of a power. -/
theorem powers (G : L.Good u) (hs : 0 ≤ s)
    (base : ∀ j < 5, Frame.Near L.Z s L.Z.bias L.Z.s1 (L.T (first (j+1))) (coord pt j) u)
    (one : ∀ j < 5, |coord pt j| ≤ 1) : Frame.Powers L.Z s 1490 L.T (place pt) L.t := by
  have H := head_ok G.head
  have o := H.ok
  have key : ∀ d k, k < 1490 → degree k = d →
      Frame.Near L.Z s L.Z.bias L.Z.s1 (L.T k) (place pt k) (d*(2*u+1) : ℕ) ∧ |place pt k| ≤ 1 := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      rcases power_cases hk with ⟨j,hj,rfl⟩ | ⟨-,-,e,-⟩
      · cases j with
        | zero =>
          rw [place_zero,H.zero]
          exact ⟨by simpa using o.near_one (s := s) H.unit H.small,by simp⟩
        | succ j => rw [first_degree j (by omega)] at hd; omega
      · omega
    | succ d ih =>
      intro k hk hd
      rcases power_cases hk with ⟨j,hj,rfl⟩ | ⟨a1,⟨j,hj,a2⟩,a3,a4,a5⟩
      · cases j with
        | zero =>
          rw [place_zero,H.zero]
          exact ⟨(o.near_one (s := s) H.unit H.small).weaken (by positivity) hs,by simp⟩
        | succ j =>
          have hj : j < 5 := by omega
          rw [place_first pt hj]
          refine ⟨(base j hj).weaken ?_ hs,one j hj⟩
          have : u ≤ (d+1)*(2*u+1) := by nlinarith
          exact_mod_cast this
      · obtain ⟨A,A1⟩ := ih _ a1 (by omega)
        have B := base j hj
        have B1 := one j hj
        rw [← place_first pt hj,← a2] at B B1
        by_cases f : ((List.range 6).any fun j => Nat.beq (first j) k) = true
        · obtain ⟨i,hi,e⟩ := List.any_eq_true.mp f
          have e := Nat.eq_of_beq_eq_true e
          have hi := List.mem_range.mp hi
          subst e
          cases i with
          | zero =>
            rw [place_zero,H.zero]
            exact ⟨(o.near_one (s := s) H.unit H.small).weaken (by positivity) hs,by simp⟩
          | succ i =>
            have hi : i < 5 := by omega
            rw [place_first pt hi]
            refine ⟨(base i hi).weaken ?_ hs,one i hi⟩
            have : u ≤ (d+1)*(2*u+1) := by nlinarith
            exact_mod_cast this
        · have c := every_at G.powers hk
          rw [Bool.not_eq_true] at f
          simp only [powerOk,force_eq,f,Bool.and_eq_true,Frame.powerOk] at c
          obtain ⟨-,⟨c1,-⟩,c2⟩ := c
          rw [a5 pt]
          refine ⟨?_,?_⟩
          · have bound : d*(2*u+1)*u ≤ 2^L.Z.p := by
              refine le_trans (Nat.mul_le_mul_right _ (le_trans ?_ H.t)) H.tu
              exact Nat.mul_le_mul_right _ (by omega)
            refine (Frame.Near.mul (δ := 1) o hs (Nat.cast_nonneg _) (A.lift o) B A1 B1 ?_ H.r2 c1 c2).weaken ?_ hs
            · rw [one_mul]; exact_mod_cast bound
            · have := H.r
              have : (L.r:ℝ) ≤ u := by exact_mod_cast this
              push_cast; linarith
          · rw [abs_mul]
            exact (mul_le_mul A1 B1 (abs_nonneg _) zero_le_one).trans (one_mul 1).le
  refine ⟨fun k hk => ?_,fun k hk => (key _ k hk rfl).2,fun k hk => ?_⟩
  · refine (key _ k hk rfl).1.weaken ?_ hs
    have d : degree k ≤ 24 := by
      rcases power_cases hk with ⟨j,hj,rfl⟩ | ⟨-,-,-,a,-⟩
      · cases j with
        | zero => decide +kernel
        | succ j => rw [first_degree j (by omega)]; norm_num
      · exact a
    exact_mod_cast (Nat.mul_le_mul_right _ d).trans H.t
  · have c := every_at G.powers hk
    simp only [powerOk,force_eq,Bool.and_eq_true,Nat.ble_eq] at c
    exact H.two ▸ c.1

variable (Q : Frame.Powers L.Z s 1490 L.T (place pt) L.t)
include Q

theorem gates (G : L.Good u) (hs : 0 ≤ s) {j : ℕ} (hj : j < 60) (used : gateSize j ≠ 0) :
    let x := (P.eval pt (entry (reversed Gate.bank) j))⁻¹
    Frame.Near L.Z s L.Z.bias L.Z.s1 (L.I j) x (L.ig j) ∧ |x| ≤ L.iv j := by
  have H := head_ok G.head
  have c := every_at G.gates hj
  simp only [gateOk,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at c
  obtain ⟨c1,c2⟩ := c.resolve_left fun e => used (Nat.eq_of_beq_eq_true e)
  obtain ⟨w,e⟩ := gate_ok hj used
  have v : L.iv j*2^L.Z.p*2^L.Z.n ≤ L.Z.s2 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c1)).trans H.v
  have := Frame.gate_sound H.ok hs Q H.j40 H.two H.rg v H.unit H.small w c2
  rw [e pt]
  exact this.2

theorem rows (G : L.Good u) (hs : 0 ≤ s) : ∀ q < 514,
    Frame.Near L.Z s L.Z.bias L.Z.s1 (L.D q) (den pt (reversed Gate.bank) (row q))⁻¹ (L.dg q) ∧
      |(den pt (reversed Gate.bank) (row q))⁻¹| ≤ L.dv q ∧ L.dg q ≤ 2^L.Z.p := by
  have H := head_ok G.head
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    have c := every_at G.rows hq
    by_cases z : rowSize q = 0
    · have e : row q = [] := by rw [row,rowList,z]; rfl
      simp only [rowOk,z,Nat.beq_refl,Bool.and_eq_true,Nat.ble_eq] at c
      obtain ⟨⟨c1,c2⟩,c3⟩ := c
      rw [e,Nat.eq_of_beq_eq_true c1]
      have o := H.ok.near_one (s := s) H.unit H.small
      refine ⟨?_,?_,c3⟩
      · simpa [den] using o.weaken (Nat.cast_nonneg (L.dg q)) hs
      · simpa [den] using (by exact_mod_cast c2 : (1:ℝ) ≤ L.dv q)
    · have n : Nat.beq (rowSize q) 0 = false := by
        rw [Bool.eq_false_iff]; intro e; exact z (Nat.eq_of_beq_eq_true e)
      have a := every_at row_shapes hq
      simp only [rowShape,n,Bool.false_or,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at a
      rcases row_cases hq with e | ⟨a1,a2,a3,e⟩
      · rw [row,rowList,n] at e; cases e
      simp only [rowOk,n,force_eq,Bool.and_eq_true,Nat.ble_eq] at c
      obtain ⟨⟨c1,c2⟩,c3⟩ := c
      have v : L.dv q*2^L.Z.p*2^L.Z.n ≤ L.Z.s2 :=
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c1)).trans H.v
      obtain ⟨g1,g2⟩ := gates Q G hs a2 a3
      obtain ⟨d1,d2,-⟩ := ih _ a1 (by omega)
      have r := Frame.row_sound H.ok hs H.rg v g1 g2 d1 d2 c3
      have d : (den pt (reversed Gate.bank) (row q))⁻¹ =
          (P.eval pt (entry (reversed Gate.bank) (rowHead q)))⁻¹ *
            (den pt (reversed Gate.bank) (row (rowTail q)))⁻¹ := by
        rw [e,den,List.map_cons,List.prod_cons,mul_inv]; rfl
      rw [d]
      exact ⟨r.1,r.2,c2⟩

/-- Every graph coefficient is known up to an explicit error. -/
theorem coefs (G : L.Good u) (hs : 0 ≤ s) {i : ℕ} (hi : i < 1105) :
    Frame.Near L.Z s L.Z.bias L.Z.s1 (L.A i)
      (Frac.eval pt (reversed Gate.bank) (coefficient Low.layout.palette i)) (L.ag i) := by
  have H := head_ok G.head
  obtain ⟨hq,e⟩ := coefficient_value hi pt
  obtain ⟨d1,d2,d3⟩ := rows Q G hs _ hq
  have c := every_at G.coefs hi
  simp only [coefOk,force_eq] at c
  rw [e]
  exact Frame.coef_sound H.ok hs Q H.j40 H.two H.ra d1 d2 d3 (form_ok hi).2 c

#print axioms powers
#print axioms coefs
end Table
end Erdos1020.LowLine
