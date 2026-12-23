import Erdos1020General.StampTable

/-! Compare directly with the stored reciprocal presentation. For the
difference variable use g = m (B-b) before making the comparison. -/

namespace Erdos1020.Stamp
open Symbolic Erdos1020.Domains Slice.Parameters Slice.Traces.Moments Slice.Traces.Moments.Code
variable {s : Point} {w : Frame} {d : Degree} {u : Power}

noncomputable section

def clears (d : Degree) (u : Power) :=
  decide (u.m ≤ d.m+u.g ∧ u.r ≤ d.r)

def direct (d : Degree) (u : Power) : Power :=
  {u with m := d.m+u.g-u.m, r := d.r-u.r, g := 0}

def delta (w : Frame) :=
  (Poly.atom w {B := 1} 1).add (Poly.atom w {b := 1} (-1))

def mix (p : Poly w) : ℕ → Poly w
  | 0 => p
  | n+1 => (mix p n).mul (delta w)

def backwards (w : Frame) (d : Degree) : P → Poly w
  | [] => Poly.zero w
  | (u,v)::l => (mix (Poly.atom w (direct d u) v) u.g).add (backwards w d l)

def back (w : Frame) (a : Frac) : Ratio w :=
  ⟨backwards w (Degree.total Gate.bank a.ds) a.num,a.ds⟩

def ready (a : Frac) :=
  let d := Degree.total Gate.bank a.ds
  a.num.all fun t => clears d t.1

theorem mix_eq (p : Poly w) (n : ℕ) (s : Point) :
    (mix p n).value s = p.value s * (s.B-s.b)^n := by
  induction n with
  | zero => simp [mix]
  | succ n ih =>
    have e : (delta w).value s = s.B-s.b := by
      simp [delta,Poly.add,Poly.atom,Power.atPoint,sub_eq_add_neg]
    rw [mix,pow_succ,← mul_assoc,← ih,← e]
    rfl

theorem power_cancel {a d g : ℕ} (h : a ≤ d+g) {m : ℝ} (p : 0 < m) :
    (m⁻¹)^d * m^(d+g-a) = (m⁻¹)^a * m^g := by
  simp only [inv_pow,inv_mul_eq_div]
  rw [div_eq_div_iff (pow_ne_zero d p.ne') (pow_ne_zero a p.ne'),
    ← pow_add,Nat.sub_add_cancel h,pow_add,mul_comm]

theorem undo_power (h : Wire.Safe s.toVars) (e : Balanced s.flip)
    (ok : clears d u = true) :
    Power.atPoint s.flip u =
      Degree.scale s.flip d * (Power.atPoint s (direct d u) * (s.B-s.b)^u.g) := by
  have hm : 0 < s.m := lt_of_lt_of_le (by norm_num) h.hm
  have hr : 0 < s.r := lt_of_lt_of_le (by norm_num) h.hr
  have hg : s.g = s.m*(s.B-s.b) := by
    change s.B = s.b + s.m⁻¹*s.g at e
    rw [e,add_sub_cancel_left,← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul]
  have v := of_decide_eq_true ok
  have em := power_cancel v.1 hm
  have er := power_cancel (g := 0) (by simpa using v.2 : u.r ≤ d.r+0) hr
  simp only [Nat.add_zero,pow_zero,mul_one] at er
  simp only [Power.atPoint,direct,Point.flip,Degree.scale,pow_zero,mul_one,hg,mul_pow]
  calc
    _ = (s.m⁻¹ ^ u.m * s.m^u.g) * (s.r⁻¹ ^ u.r) * s.b^u.b * s.B^u.B *
        s.bt^u.bt * s.Bt^u.Bt * (s.B-s.b)^u.g := by ring
    _ = _ := by rw [← em,← er]; ring

theorem backwards_ok (h : Wire.Safe s.toVars) (e : Balanced s.flip) (w : Frame)
    {l : P} (ok : l.all (fun t => clears d t.1) = true) :
    P.eval s.flip l = Degree.scale s.flip d * (backwards w d l).value s := by
  induction l with
  | nil => simp [backwards,Poly.zero]
  | cons p l ih =>
    rcases p with ⟨u,v⟩
    rw [List.all_cons,Bool.and_eq_true] at ok
    simp only [eval_cons,backwards,Poly.add,mix_eq,Poly.atom,
      undo_power h e ok.1,ih ok.2]
    ring

theorem back_ok (h : Wire.Safe s.toVars) (e : Balanced s.flip) (w : Frame)
    {a : Frac} (ok : ready a = true) :
    Ratio.eval s (back w a) = Frac.eval s.flip (reversed Gate.bank) a := by
  have pr := backwards_ok (d := Degree.total Gate.bank a.ds) (l := a.num) h e w ok
  rw [Frac.eval,Degree.reverse_den h,pr,mul_div_mul_left _ _ (Degree.flip_nz h _)]
  rfl

end

#print axioms undo_power
#print axioms back_ok
end Erdos1020.Stamp
