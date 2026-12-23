import Erdos1020General.TriStates
import Erdos1020General.TriConeData
import Erdos1020General.TriCore

/-! The means force the weighted inequality, and in the case of equality only
four score types occur. -/

open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace Erdos1020.Tri

/-- Squares at the flagged positions. -/
def fsq : List Bool → List ℝ → ℝ
  | f :: fs, t :: ts => (if f then t*t else 0) + fsq fs ts
  | _, _ => 0

theorem one_spec {n : ℕ} {a b m : ℤ} {q : Pz} (s : seg (psd 1) n a b m [[q]] = true) (hm : 0 < m) (ab : a < b)
    {x : ℝ} (lo : a ≤ m * x) (hi : m * x ≤ b) : 0 ≤ vz x q := by
  have := seg_spec isEv_int (fun a c => by simp [Zs.sm]) (fun M => psd_spec 1 M) s hm ab lo hi [1]
  simpa [qv, dot] using this

theorem cone_spec {n : ℕ} {a b m : ℤ} (hm : 0 < m) (ab : a < b) {x : ℝ} (lo : a ≤ m * x) (hi : m * x ≤ b) :
    ∀ (fs : List Bool) (M : List (List Pz)), okC n a b m fs M = true → ∀ t : List ℝ, (∀ c ∈ t, 0 ≤ c) →
      fsq fs t ≤ qv (vz x) M t
  | [], [], _, t, _ => by simp [fsq, qv]
  | [], _ :: _, h, _, _ => by simp [okC] at h
  | _ :: _, [], h, _, _ => by simp [okC] at h
  | _ :: _, [] :: _, h, _, _ => by simp [okC] at h
  | f :: fs, (d :: r) :: M, h, [], _ => by simp [fsq, qv]
  | f :: fs, (d :: r) :: M, h, t :: ts, p => by
    simp only [okC, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have t0 : 0 ≤ t := p t (by simp)
    have pt : ∀ c ∈ ts, 0 ≤ c := fun c hc => p c (by simp [hc])
    have rc := cone_spec hm ab lo hi fs M h3 ts pt
    have dr : ∀ (r : List Pz), (∀ q ∈ r, 0 ≤ vz x q) → ∀ ts : List ℝ, (∀ c ∈ ts, 0 ≤ c) →
        0 ≤ dot (vz x) r ts := by
      intro r
      induction r with
      | nil => intro _ ts _; simp [dot]
      | cons q r i =>
        intro hq ts hs
        cases ts with
        | nil => simp [dot]
        | cons s ts =>
          exact add_nonneg (mul_nonneg (hq q (by simp)) (hs s (by simp)))
            (i (fun q h => hq q (by simp [h])) ts fun c h => hs c (by simp [h]))
    have d2 := dr r (fun q hq => one_spec (h2 q hq) hm ab lo hi) ts pt
    have d1 : (if f then t*t else 0) ≤ t * (vz x d * t) := by
      cases f with
      | false =>
        have d1 : 0 ≤ vz x d := one_spec h1 hm ab lo hi
        have := mul_nonneg (mul_nonneg t0 t0) d1
        show 0 ≤ _
        linarith
      | true =>
        have d1 : 0 ≤ vz x (d + pz [-1]) := one_spec h1 hm ab lo hi
        have e : vz x (pz [-1]) = -1 := by simp [vz, pz, Po.ev]
        rw [(ev_z x).add, e] at d1
        have := mul_nonneg (mul_nonneg t0 t0) d1
        show t*t ≤ _
        linarith
    simp only [fsq, qv, dot]
    nlinarith [mul_nonneg t0 d2]

theorem dot_scale {A : Type} (e : A → ℝ) (k : ℝ) : ∀ (u : List A) (t : List ℝ),
    dot e u (t.map (k * ·)) = k * dot e u t
  | [], t => by simp [dot]
  | a :: u, [] => by simp [dot]
  | a :: u, t :: ts => by simp only [List.map, dot, dot_scale e k u ts]; ring

theorem gen_dot (x : ℝ) (a : ℤ) : ∀ (l : List ℤ) (B : List Pz), l.length = B.length → ∀ ts : List ℝ,
    dot (vz x) (List.zipWith (fun (c : ℤ) (b : Pz) => pz [12*c, -8*c] + pz [a] * b) l B) ts =
      (12-8*x) * dot zr l ts + a * dot (vz x) B ts
  | [], [], _, ts => by simp [dot]
  | c :: l, b :: B, h, [] => by simp [dot]
  | c :: l, b :: B, h, t :: ts => by
    simp only [List.zipWith_cons_cons, dot, gen_dot x a l B (by simpa using h) ts, (ev_z x).add, (ev_z x).mul]
    have e1 : vz x (pz [12*c, -8*c]) = (12-8*x)*c := by simp [vz, pz, Po.ev]; ring
    have e2 : vz x (pz [a]) = a := by simp [vz, pz, Po.ev]
    rw [e1, e2]; ring

/-- Coordinates of a distribution in the cone. -/
def cor (x : ℝ) : List ℝ → List ℝ
  | [] => []
  | p :: ps => (p - dot (vz x) bal ps / (12-8*x)) :: ps

theorem genv_dot {x : ℝ} (hx : 12-8*x ≠ 0) {l : List ℤ} (hl : l.length = 15) (p : List ℝ) :
    dot (vz x) (genv l) (cor x p) = (12-8*x) * dot zr l p := by
  cases l with
  | nil => simp at hl
  | cons a l =>
    cases p with
    | nil => simp [cor, dot]
    | cons p ps =>
      simp only [genv, cor, dot]
      rw [gen_dot x a l bal (by rw [bal_eq]; simpa using hl)]
      have e1 : vz x (pz [12*a, -8*a]) = (12-8*x)*a := by simp [vz, pz, Po.ev]; ring
      rw [e1]; field_simp; ring

theorem bal_dot (x : ℝ) : ∀ ps : List ℝ, dot (vz x) bal ps =
    (5-2*x) * (dot zr (tab fam.one).tail ps - dot zr (tab fam.g).tail ps) - (4-2*x) * dot zr (tab fam.h).tail ps := by
  have e1 : (tab fam.one).tail = [12,12,12,12,12,12,12,12,12,12,12,12,12,12] := by rfl
  have e2 : (tab fam.g).tail = [4,8,12,0,2,4,4,6,8,6,8,10,6,8] := by rfl
  have e3 : (tab fam.h).tail = [4,4,0,0,0,0,0,0,0,0,0,0,4,4] := by rfl
  rw [bal_eq, e1, e2, e3]
  have s (a b c d : ℤ) (u v : List ℤ) (B : List Pz) (h : (a:ℝ) = 5*(12-c) - 4*d) (h' : (b:ℝ) = -2*(12-c) + 2*d)
      (w : List ℤ) (i : ∀ ps : List ℝ, dot (vz x) B ps = (5-2*x) * (dot zr w ps - dot zr u ps) - (4-2*x) * dot zr v ps) :
      ∀ ps : List ℝ, dot (vz x) (pz [a,b] :: B) ps =
        (5-2*x) * (dot zr (12 :: w) ps - dot zr (c :: u) ps) - (4-2*x) * dot zr (d :: v) ps := by
    intro ps
    cases ps with
    | nil => simp [dot]
    | cons p ps =>
      simp only [dot, i ps]
      have : vz x (pz [a,b]) = a + x*b := by simp [vz, pz, Po.ev]
      rw [this, h, h']; push_cast; ring
  repeat (refine s _ _ _ _ _ _ _ (by norm_num) (by norm_num) _ ?_)
  intro ps; simp [dot]

theorem cst_hom (w : Wt ℝ) (m : MomV ℝ) (h : m.one = 1) : cstV rpr w m =
    cst w ⟨m.g, m.h, m.gg, m.gh, m.hh, m.same, m.spare, m.a2, m.a3, m.a4, m.b2, m.b4, m.b5, m.b6, m.c2, m.c3, m.c4⟩ := by
  simp only [cstV, cF0, cF1, cA, cB0, cB1, cC, cW0, cW1, cQ, dif2, cst, rpr, h]; ring

/-- Evaluation of the computed matrix. -/
theorem coneM_eval (x : ℝ) (t : List ℝ) : qv (vz x) coneM t =
    cstV rpr (wX x) (fam.map fun f => dot (vz x) (genv (tab f)) t) := by
  have h := ev_z x
  have q (u v : Qf Pz) : qv (vz x) (u+v).l t = qv (vz x) u.l t + qv (vz x) v.l t := qv_tadd h _ _ _
  have p (c : Pz) (u v : Ve Pz) : qv (vz x) (prV c u v).l t = rpr (vz x c) (dot (vz x) u.l t) (dot (vz x) v.l t) :=
    qv_outer h _ _ _ _
  simp only [coneM, wtz, vec, cstV, cF0, cF1, cA, cB0, cB1, cC, cW0, cW1, cQ, dif2, q, p, h.neg, wX, Wt.map, MomV.map]

/-- Distributions on the fifteen types with nonnegative balance. -/
theorem block {x : ℝ} (x0 : 0 ≤ x) (x1 : 3*x ≤ 1) {p : List ℝ} (hp : ∀ c ∈ p, 0 ≤ c)
    (h1 : dot zr (tab fam.one) p = 12) (hl : p.length = 15)
    (le : cstV rpr (wX x) (fam.map fun f => dot zr (tab f) p / 12) ≤ 0) :
    let s := (5-2*x) * dot zr (tab fam.g) p + (4-2*x) * dot zr (tab fam.h) p - 12 * (5-2*x)
    s ≤ 0 ∧ (s = 0 → fsq (false :: flags.tail) p = 0) := by
  intro s
  have hx : (0:ℝ) < 12-8*x := by linarith
  cases p with
  | nil => simp at hl
  | cons p ps =>
  have a1 : tab fam.one = 12 :: (tab fam.one).tail := by rfl
  have a2 : tab fam.g = 8 :: (tab fam.g).tail := by rfl
  have a3 : tab fam.h = 8 :: (tab fam.h).tail := by rfl
  have hs : s = (12-8*x) * (p - dot (vz x) bal ps / (12-8*x)) := by
    have : (12-8*x) * (p - dot (vz x) bal ps / (12-8*x)) = (12-8*x)*p - dot (vz x) bal ps := by field_simp
    rw [this, bal_dot]
    simp only [s]
    rw [a1] at h1
    rw [a2, a3]
    simp only [dot, List.tail_cons] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination (5-2*x) * h1
  set k : ℝ := 1/(12*(12-8*x)) with hk
  have k0 : 0 < k := by positivity
  let t := (cor x (p :: ps)).map (k * ·)
  have ev : qv (vz x) coneM t = cstV rpr (wX x) (fam.map fun f => dot zr (tab f) (p :: ps) / 12) := by
    rw [coneM_eval]
    congr 2; ext f
    simp only [t]
    rw [dot_scale, genv_dot hx.ne' (by simp [tab, types]), hk]; field_simp
  have main (s0 : 0 ≤ s) : fsq flags t ≤ 0 := by
    refine (cone_spec (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith) flags coneM cone_ok t ?_).trans
      (ev.trans_le le)
    intro c hc
    obtain ⟨c', hc, e⟩ := List.mem_map.mp hc
    rw [← e]
    refine mul_nonneg k0.le ?_
    rcases List.mem_cons.mp hc with e | e
    · rw [e]
      by_contra! neg
      have := mul_neg_of_pos_of_neg hx neg
      rw [← hs] at this; linarith
    · exact hp _ (List.mem_cons_of_mem _ e)
  have pos : ∀ (fs : List Bool) (t : List ℝ), 0 ≤ fsq fs t := by
    intro fs
    induction fs with
    | nil => intro t; simp [fsq]
    | cons f fs i =>
      intro t
      cases t with
      | nil => simp [fsq]
      | cons c t => simp only [fsq]; have := i t; split_ifs <;> nlinarith [mul_self_nonneg c]
  have scl : ∀ (fs : List Bool) (t : List ℝ), fsq fs (t.map (k * ·)) = k*k*fsq fs t := by
    intro fs
    induction fs with
    | nil => intro t; simp [fsq]
    | cons f fs i =>
      intro t
      cases t with
      | nil => simp [fsq]
      | cons c t => simp only [List.map, fsq, i t]; split_ifs <;> ring
  have fl : flags = true :: flags.tail := by rfl
  have fin (s0 : 0 ≤ s) : (p - dot (vz x) bal ps / (12-8*x)) = 0 ∧ fsq flags.tail ps = 0 := by
    have m := main s0
    simp only [t] at m
    rw [scl, cor, fl] at m
    simp only [fsq, if_true] at m
    have a := pos flags.tail ps
    have kk := mul_pos k0 k0
    set c := p - dot (vz x) bal ps / (12-8*x)
    have b := mul_self_nonneg c
    have z : c*c + fsq flags.tail ps ≤ 0 := by
      by_contra! q
      have := mul_pos kk q
      linarith
    exact ⟨mul_self_eq_zero.mp (by linarith), by linarith⟩
  refine ⟨?_, fun e => ?_⟩
  · by_contra! q
    have := (fin q.le).1
    rw [this, mul_zero] at hs; linarith
  · simp only [fsq]
    rw [(fin e.ge).2]; simp
#print axioms block
end Erdos1020.Tri
