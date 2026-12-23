import Erdos1020General.TriEval
import Mathlib.Tactic.Linarith

/-! Kernel check that a quadratic form with polynomial coefficients is
nonnegative on an interval. -/

set_option linter.unusedSectionVars false
namespace Erdos1020.Tri

/-! ### Integer forms -/

def sq : List ℤ → List (List ℤ)
  | [] => []
  | c :: b => (c*c :: b.map (2*c * ·)) :: sq b
/-- `k * a - b` -/
def lsub (k : ℤ) : List ℤ → List ℤ → List ℤ
  | [], v => v.map (-1 * ·)
  | a :: u, [] => k*a :: lsub k u []
  | a :: u, b :: v => (k*a - b) :: lsub k u v
def tsub (k : ℤ) : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], v => v.map (·.map (-1 * ·))
  | a :: u, [] => lsub k a [] :: tsub k u []
  | a :: u, b :: v => lsub k a b :: tsub k u v
/-- Elimination of one variable after another. -/
def psd : ℕ → List (List ℤ) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n+1, [] :: M => psd n M
  | n+1, (a :: b) :: M =>
    if a = 0 then b.all (· == 0) && psd n M else decide (0 < a) && psd n (tsub (4*a) M (sq b))

/-! ### Homogeneous coefficients -/

/-- Integer multiples in the coefficient ring. -/
class Zs (C : Type) where
  sm : ℤ → C → C
instance : Zs ℤ := ⟨fun a b => a * b⟩
instance {C} [Zs C] : Zs (Po C) := ⟨fun a p => List.map (Zs.sm a) p⟩

section
variable {C : Type} [Add C] [Zero C] [Zs C]
def hd : List C → C
  | [] => 0
  | a :: _ => a
def mulLin (a b : ℤ) : ℕ → C → List C → List C
  | 0, p, _ => [Zs.sm b p]
  | n+1, p, l => (Zs.sm a (hd l) + Zs.sm b p) :: mulLin a b n (hd l) l.tail
/-- Powers of `m (u+v)`, highest first. -/
def pows (m : ℤ) : ℕ → List (List ℤ)
  | 0 => []
  | 1 => [[1]]
  | n+2 => match pows m (n+1) with
    | [] => []
    | w :: ws => mulLin m m (n+1) 0 w :: w :: ws
def hom (a b : ℤ) : ℕ → List (List ℤ) → List C → List C
  | n+1, w :: ws, c :: p => ladd (w.map (Zs.sm · c)) (mulLin a b n 0 (hom a b n ws p))
  | _, _, _ => []
/-- Every coefficient matrix passes `chk`. -/
def slices (chk : List (List C) → Bool) : ℕ → List (List (List C)) → Bool
  | 0, _ => true
  | n+1, M => chk (M.map (·.map hd)) && slices chk n (M.map (·.map List.tail))
/-- Check on the interval from `a/m` to `b/m`. -/
def seg (chk : List (List C) → Bool) (n : ℕ) (a b m : ℤ) (M : List (List (List C))) : Bool :=
  let ws := pows m n
  M.all (·.all fun p => p.length ≤ n) && slices chk n (M.map (·.map (hom a b n ws)))
end

noncomputable section
theorem dot_congr {A B : Type} (e : A → ℝ) (e' : B → ℝ) (f : A → B) (k : ℝ) :
    ∀ (u : List A), (∀ a ∈ u, e' (f a) = k * e a) → ∀ t, dot e' (u.map f) t = k * dot e u t
  | [], _, t => by simp [dot]
  | a :: u, _, [] => by simp [dot]
  | a :: u, h, t :: ts => by
    simp only [List.map, dot, h a (by simp), dot_congr e e' f k u (fun b hb => h b (by simp [hb])) ts]; ring
theorem qv_congr {A B : Type} (e : A → ℝ) (e' : B → ℝ) (f : A → B) (k : ℝ) :
    ∀ (M : List (List A)), (∀ a ∈ M, ∀ b ∈ a, e' (f b) = k * e b) → ∀ t,
      qv e' (M.map (·.map f)) t = k * qv e M t
  | [], _, t => by simp [qv]
  | a :: M, _, [] => by simp [qv]
  | a :: M, h, t :: ts => by
    simp only [List.map, qv, dot_congr e e' f k a (h a (by simp)),
      qv_congr e e' f k M (fun b hb => h b (by simp [hb])) ts]; ring

abbrev zr : ℤ → ℝ := fun a => (a:ℝ)
theorem dot_two (c : ℤ) (b t) : dot zr (b.map (2*c * ·)) t = 2 * c * dot zr b t := by
  refine dot_congr zr zr _ _ b (fun a _ => ?_) t
  push_cast; ring
theorem qv_sq : ∀ b t, qv zr (sq b) t = dot zr b t ^ 2
  | [], t => by simp [sq, qv, dot]
  | c :: b, [] => by simp [sq, qv, dot]
  | c :: b, t :: ts => by simp only [sq, qv, dot, dot_two, qv_sq b ts]; push_cast; ring
theorem dot_lsub (k) : ∀ u v t, dot zr (lsub k u v) t = k * dot zr u t - dot zr v t
  | [], v, t => by
    rw [lsub, dot_congr zr zr (-1 * ·) (-1) v (fun a _ => by push_cast; ring) t]; simp [dot]
  | a :: u, [], [] => by simp [dot]
  | a :: u, b :: v, [] => by simp [dot]
  | a :: u, [], t :: ts => by simp only [lsub, dot, dot_lsub k u [] ts]; push_cast; ring
  | a :: u, b :: v, t :: ts => by simp only [lsub, dot, dot_lsub k u v ts]; push_cast; ring
theorem qv_tsub (k) : ∀ u v t, qv zr (tsub k u v) t = k * qv zr u t - qv zr v t
  | [], v, t => by
    rw [tsub, qv_congr zr zr (-1 * ·) (-1) v (fun a _ b _ => by push_cast; ring) t]; simp [qv]
  | a :: u, [], [] => by simp [qv]
  | a :: u, b :: v, [] => by simp [qv]
  | a :: u, [], t :: ts => by simp only [tsub, qv, qv_tsub k u [] ts, dot_lsub, dot]; ring
  | a :: u, b :: v, t :: ts => by simp only [tsub, qv, qv_tsub k u v ts, dot_lsub]; ring
theorem dot_all_zero : ∀ b : List ℤ, b.all (· == 0) = true → ∀ t, dot zr b t = 0
  | [], _, t => by simp [dot]
  | a :: b, _, [] => by simp [dot]
  | a :: b, h, t :: ts => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [dot, dot_all_zero b h.2 ts, h.1]; simp

theorem psd_spec : ∀ n M, psd n M = true → ∀ t, 0 ≤ qv zr M t
  | _, [], _, t => by simp [qv]
  | 0, _ :: _, h, t => by simp [psd] at h
  | n+1, r :: M, _, [] => by simp [qv]
  | n+1, [] :: M, h, t :: ts => by
    simp only [psd] at h
    simpa only [qv, dot, mul_zero, zero_add] using psd_spec n M h ts
  | n+1, (a :: b) :: M, h, t :: ts => by
    simp only [psd] at h
    split_ifs at h with z
    · rw [Bool.and_eq_true] at h
      have := psd_spec n M h.2 ts
      simp only [qv, dot, z, dot_all_zero b h.1 ts]
      simpa using this
    · rw [Bool.and_eq_true, decide_eq_true_iff] at h
      have q := psd_spec n _ h.2 ts
      rw [qv_tsub, qv_sq] at q
      push_cast at q
      have p : (0:ℝ) < a := by exact_mod_cast h.1
      have s : 4 * a * qv zr ((a :: b) :: M) (t :: ts) =
          (2 * a * t + dot zr b ts)^2 + (4 * a * qv zr M ts - dot zr b ts ^ 2) := by
        simp only [qv, dot]; ring
      refine nonneg_of_mul_nonneg_right (a := 4 * (a:ℝ)) ?_ (by linarith)
      rw [s]; positivity

/-- Homogeneous evaluation with `n` coefficients. -/
def hv {C : Type} [Zero C] (e : C → ℝ) (u v : ℝ) : ℕ → List C → ℝ
  | 0, _ => 0
  | n+1, l => e (hd l) * u^n + v * hv e u v n l.tail
/-- The first `n` terms of a polynomial. -/
def evT {C : Type} (e : C → ℝ) (x : ℝ) : ℕ → List C → ℝ
  | n+1, a :: p => e a + x * evT e x n p
  | _, _ => 0

section
variable {C : Type} [Add C] [Mul C] [Neg C] [Zero C] [One C] [Zs C] {e : C → ℝ} (h : IsEv e)
  (hz : ∀ (a : ℤ) c, e (Zs.sm a c) = a * e c) {u v : ℝ}
omit [Add C] [Mul C] [Neg C] [Zero C] [One C] [Zs C] in
theorem evT_eq {x : ℝ} : ∀ n (p : List C), p.length ≤ n → evT e x n p = Po.ev e x p
  | 0, [], _ => rfl
  | n+1, [], _ => rfl
  | n+1, a :: p, l => by simp only [evT, Po.ev, evT_eq n p (by simpa using l)]
include h
theorem hv_nil : ∀ n, hv e u v n [] = 0
  | 0 => rfl
  | n+1 => by simp only [hv, hd, h.zero, List.tail_nil, hv_nil n]; ring
theorem hv_ladd : ∀ n p q, hv e u v n (ladd p q) = hv e u v n p + hv e u v n q
  | 0, p, q => by simp [hv]
  | n+1, [], q => by simp [ladd, hv_nil h]
  | n+1, a :: p, [] => by simp [ladd, hv_nil h]
  | n+1, a :: p, b :: q => by simp only [ladd, hv, hd, h.add, List.tail_cons, hv_ladd n p q]; ring
include hz
theorem hv_mulLin (a b : ℤ) : ∀ n p l, hv e u v (n+1) (mulLin a b n p l) =
    (a*u + b*v) * hv e u v n l + b * e p * u^n
  | 0, p, l => by simp [mulLin, hv, hd, hz]
  | n+1, p, l => by
    rw [hv]
    simp only [mulLin, show ∀ (a : C) l, hd (a :: l) = a from fun _ _ => rfl, List.tail_cons]
    rw [hv_mulLin a b n, h.add, hz, hz, hv]; ring
theorem hv_map (c : C) : ∀ n w, hv e u v n (w.map (Zs.sm · c)) = hv zr u v n w * e c
  | 0, w => by simp [hv]
  | n+1, [] => by simp [hv_nil h, hv_nil isEv_int]
  | n+1, a :: w => by simp only [List.map, hv, hd, List.tail_cons, hv_map c n w, hz]; ring
end

/-- The recorded powers are right. -/
def Good (m : ℤ) (u v : ℝ) : List (List ℤ) → Prop
  | [] => True
  | w :: ws => hv zr u v (ws.length+1) w = m^ws.length ∧ Good m u v ws
theorem pows_good (m : ℤ) {u v : ℝ} (s : u + v = 1) : ∀ n, (pows m n).length = n ∧ Good m u v (pows m n)
  | 0 => ⟨rfl, trivial⟩
  | 1 => ⟨rfl, by simp [Good, pows, hv, hd]⟩
  | n+2 => by
    have ⟨i, j⟩ := pows_good m s (n+1)
    simp only [pows]
    split
    · next e => rw [e] at i; simp at i
    · next w ws e =>
      rw [e] at i j
      have k : ws.length = n := by simpa using i
      refine ⟨by simp [k], ?_, j⟩
      rw [List.length_cons, k, hv_mulLin isEv_int (fun a c => by simp [Zs.sm]), ← k, j.1]
      push_cast
      linear_combination (m:ℝ)^(ws.length+1) * s

section
variable {C : Type} [Add C] [Mul C] [Neg C] [Zero C] [One C] [Zs C] {e : C → ℝ} (h : IsEv e)
  (hz : ∀ (a : ℤ) c, e (Zs.sm a c) = a * e c) {u v x : ℝ} {a b m : ℤ}
include h hz
theorem hv_hom (hx : m * x = a * u + b * v) : ∀ n ws (p : List C), ws.length = n → Good m u v ws →
    m * hv e u v n (hom a b n ws p) = m^n * evT e x n p
  | 0, ws, p, _, _ => by simp [hv, evT]
  | n+1, [], p, l, _ => by simp at l
  | n+1, w :: ws, [], _, _ => by simp [hom, hv_nil h, evT]
  | n+1, w :: ws, c :: p, l, g => by
    have k : ws.length = n := by simpa using l
    have i := hv_hom hx n ws p k g.2
    have j := g.1
    rw [k] at j
    simp only [hom, evT, hv_ladd h, hv_map h hz, hv_mulLin h hz, j, h.zero]
    rw [← hx]
    linear_combination x * m * i

theorem slices_spec (hu : 0 ≤ u) (hv' : 0 ≤ v) {chk : List (List C) → Bool}
    (ok : ∀ M, chk M = true → ∀ t, 0 ≤ qv e M t) : ∀ n M, slices chk n M = true → ∀ t,
    0 ≤ qv (hv e u v n) M t
  | 0, M, _, t => by
    have := qv_congr (hv e u v 0) (hv e u v 0) id 0 M (fun a _ b _ => by simp [hv]) t
    simp at this
    rw [this]
  | n+1, M, s, t => by
    simp only [slices, Bool.and_eq_true] at s
    have p := ok _ s.1 t
    have q := slices_spec hu hv' ok n _ s.2 t
    have split : ∀ (M : List (List (List C))) t, qv (hv e u v (n+1)) M t =
        u^n * qv e (M.map (·.map hd)) t + v * qv (hv e u v n) (M.map (·.map List.tail)) t := by
      have one : ∀ (a : List (List C)) t, dot (hv e u v (n+1)) a t =
          u^n * dot e (a.map hd) t + v * dot (hv e u v n) (a.map List.tail) t := by
        intro a
        induction a with
        | nil => intro t; simp [dot]
        | cons c a i => intro t; cases t with
          | nil => simp [dot]
          | cons t ts => simp only [List.map, dot, i]; rw [hv]; ring
      intro M
      induction M with
      | nil => intro t; simp [qv]
      | cons c M i => intro t; cases t with
        | nil => simp [qv]
        | cons t ts => simp only [List.map, qv, i, one]; ring
    rw [split]
    positivity

/-- Soundness of the interval check. -/
theorem seg_spec {chk : List (List C) → Bool} (ok : ∀ M, chk M = true → ∀ t, 0 ≤ qv e M t) {n : ℕ}
    {M : List (List (List C))} (s : seg chk n a b m M = true) (hm : 0 < m) (ab : a < b)
    (lo : a ≤ m * x) (hi : m * x ≤ b) (t) : 0 ≤ qv (Po.ev e x) M t := by
  simp only [seg, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff] at s
  have d : (0:ℝ) < b - a := by have : (a:ℝ) < b := by exact_mod_cast ab
                               linarith
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have su : (b - m*x)/(b-a) + (m*x - a)/(b-a) = 1 := by field_simp; ring
  have g := pows_good m su n
  have hx : (m:ℝ) * x = a * ((b - m*x)/(b-a)) + b * ((m*x - a)/(b-a)) := by field_simp; ring
  have p := slices_spec h hz (u := (b - m*x)/(b-a)) (v := (m*x - a)/(b-a)) (div_nonneg (by linarith) d.le)
    (div_nonneg (by linarith) d.le) ok n _ s.2 t
  rw [qv_congr (Po.ev e x) _ _ (m^n/m) M (fun r hr q hq => by
    have := hv_hom h hz hx n _ q g.1 g.2
    rw [evT_eq n q (s.1 r hr q hq)] at this
    field_simp
    linarith)] at p
  exact nonneg_of_mul_nonneg_right p (by positivity)
end
#print axioms psd_spec
#print axioms seg_spec
end
end Erdos1020.Tri
