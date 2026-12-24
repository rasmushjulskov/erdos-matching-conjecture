import Erdos1020General.LowLineBall
import Erdos1020General.RankThreeRoot
import Erdos1020General.CertScores
import Erdos1020General.SignWitnessDyadIndex

/-! The weights of a line are Gram entries of factors that are linear in `s`.
A weight is a word of three lanes in the base of the line, and a factor row
packs its entries, each of two lanes 72 bits apart, at distance 104 bits. -/

open Finset
namespace Erdos1020.LowLine
open RankThree Slice.Certificate Slice.SignWitness.Replay

variable {s : ℝ} {K o d x y i j n k : ℕ} {w : ℕ → ℕ}

theorem same {f : ℕ → ℕ} {x y : ℝ} (a : Law s f x) (b : Law s f y) : x = y :=
  a.eq b (f 1+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) rfl

/-- Constants for the weights of a line. -/
structure Load where
  w : ℕ                 -- bits of a lane
  k : ℕ                 -- a centred lane is at most `2^k`
  bias : ℕ              -- the word with three lanes `2^k`
  mask : ℕ

namespace Load

def ok (Q : Load) : Bool := Nat.blt Q.k Q.w && Nat.ble Q.k 64 &&
  Nat.beq Q.bias (2^Q.k+2^Q.w*(2^Q.k+2^Q.w*2^Q.k)) && Nat.beq Q.mask (LowLine.mask Q.w (Q.k+1) 3)

structure Ok (Q : Load) : Prop where
  kw : Q.k < Q.w
  k64 : Q.k ≤ 64
  bias : Q.bias = 2^Q.k+2^Q.w*(2^Q.k+2^Q.w*2^Q.k)
  mask : Q.mask = LowLine.mask Q.w (Q.k+1) 3

theorem ok_iff {Q : Load} (h : Q.ok = true) : Ok Q := by
  simp only [ok,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

/-- The lanes of a weight stay below twice the bias. -/
def fits (Q : Load) (a : ℕ) : Bool := Nat.blt a (2^(Q.w*3)) && Nat.beq (Nat.land a Q.mask) 0

/-- The centred value of a weight word. -/
noncomputable def value (Q : Load) (s : ℝ) (a : ℕ) : ℝ := real s Q.w 3 a - real s Q.w 3 Q.bias

variable {Q : Load}

theorem Ok.lt (o : Ok Q) : 2^Q.k < 2^Q.w := Nat.pow_lt_pow_right (by norm_num) o.kw

theorem spread_bias (o : Ok Q) (n : ℕ) :
    spread Q.w 3 Q.bias n = 2^Q.k+n*(2^Q.k+n*(2^Q.k)) := by
  have p := Nat.two_pow_pos Q.w
  have l := o.lt
  rw [o.bias]
  simp only [spread,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.add_mul_div_left _ _ p,
    Nat.div_eq_of_lt l,Nat.zero_add,Nat.mul_zero,Nat.add_zero]

theorem real_three (s : ℝ) (w a : ℕ) : real s w 3 a =
    (a%2^w : ℕ)+s*((a/2^w%2^w : ℕ)+s*((a/2^w/2^w%2^w : ℕ):ℝ)) := by
  refine same (real_law s w 3 a) ?_
  have := (Law.const (s := s) (a%2^w)).add (Law.var.mul ((Law.const (a/2^w%2^w)).add
    (Law.var.mul ((Law.const (a/2^w/2^w%2^w)).add (Law.var.mul (Law.const 0))))))
  simpa [spread] using this

theorem fits_sum (o : Ok Q) {a : ℕ} (h : Q.fits a = true) :
    a < 2^(Q.w*3) ∧ spread Q.w 3 a 1 ≤ 3*2^(Q.k+1) := by
  simp only [fits,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  exact ⟨h.1,lanes_sum o.kw 3 a (o.mask ▸ h.2)⟩

theorem bias_sum (o : Ok Q) : spread Q.w 3 Q.bias 1 ≤ 3*2^(Q.k+1) := by
  rw [spread_bias o]; rw [pow_succ]; omega

theorem bias_lt (o : Ok Q) : Q.bias < 2^(Q.w*3) := by
  have l := o.lt
  have a : 2^Q.k+2^Q.w*2^Q.k < 2^Q.w*2^Q.w := by nlinarith [Nat.two_pow_pos Q.k]
  have b : 2^(Q.w*3) = 2^Q.w*(2^Q.w*2^Q.w) := by rw [← pow_add,← pow_add]; congr 1; ring
  rw [o.bias,b]; nlinarith [Nat.two_pow_pos Q.w]

/-- A weight is at most `2^k (1+s)^2`. -/
theorem abs_value (o : Ok Q) (hs : 0 ≤ s) {a : ℕ} (h : Q.fits a = true) :
    |Q.value s a| ≤ 2^Q.k*(1+s)^2 := by
  simp only [fits,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
  have m := o.mask ▸ h.2
  have p := Nat.two_pow_pos Q.w
  have lane : ∀ l b, b &&& LowLine.mask Q.w (Q.k+1) (l+1) = 0 →
      b%2^Q.w < 2^(Q.k+1) ∧ b/2^Q.w &&& LowLine.mask Q.w (Q.k+1) l = 0 := by
    intro l b e
    have c : 2^Q.w-2^(Q.k+1) < 2^Q.w := Nat.sub_lt p (Nat.two_pow_pos _)
    refine ⟨small_lane o.kw (Nat.mod_lt _ p) ?_,?_⟩
    · have := congrArg (· % 2^Q.w) e
      simpa only [Nat.and_mod_two_pow,LowLine.mask,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt c,
        Nat.zero_mod] using this
    · have := congrArg (· / 2^Q.w) e
      simpa only [Nat.and_div_two_pow,LowLine.mask,Nat.add_mul_div_left _ _ p,
        Nat.div_eq_of_lt c,Nat.zero_add,Nat.zero_div] using this
  obtain ⟨a0,m⟩ := lane 2 a m
  obtain ⟨a1,m⟩ := lane 1 _ m
  obtain ⟨a2,-⟩ := lane 0 _ m
  have hb : real s Q.w 3 Q.bias = 2^Q.k+s*(2^Q.k+s*2^Q.k) := by
    have r := real_law s Q.w 3 Q.bias
    rw [show spread Q.w 3 Q.bias = fun n => 2^Q.k+n*(2^Q.k+n*(2^Q.k)) from
      funext (spread_bias o)] at r
    refine same r ?_
    have := (Law.const (s := s) (2^Q.k)).add (Law.var.mul ((Law.const (2^Q.k)).add
      (Law.var.mul (Law.const (2^Q.k)))))
    exact_mod_cast this
  have cast : ∀ {b : ℕ}, b < 2^(Q.k+1) → |(b:ℝ)-2^Q.k| ≤ 2^Q.k := by
    intro b hb
    have : (b:ℝ) < 2^(Q.k+1) := by exact_mod_cast hb
    rw [pow_succ] at this
    have := Nat.cast_nonneg (α := ℝ) b
    rw [abs_le]; constructor <;> linarith
  have b0 := abs_le.mp (cast a0)
  have b1 := abs_le.mp (cast a1)
  have b2 := abs_le.mp (cast a2)
  have hs2 : 0 ≤ s*s := mul_nonneg hs hs
  rw [value,real_three,hb]
  have pk : (0:ℝ) < 2^Q.k := by positivity
  have c1 := mul_le_mul_of_nonneg_left b1.1 hs
  have c1' := mul_le_mul_of_nonneg_left b1.2 hs
  have c2 := mul_le_mul_of_nonneg_left b2.1 hs2
  have c2' := mul_le_mul_of_nonneg_left b2.2 hs2
  have e := mul_nonneg pk.le hs
  rw [abs_le]; constructor <;> nlinarith

/-- A blank word has value zero. -/
theorem value_blank {a : ℕ} (h : Nat.beq a Q.bias = true) : Q.value s a = 0 := by
  rw [value,Nat.eq_of_beq_eq_true h,sub_self]

end Load

/-- Lanes of a factor entry are 72 bits apart and use 30 bits. -/
abbrev gap : ℕ := 2^72
def cellMask : ℕ := 0xffffffffffc0000000ffffffffffc0000000
def cellBias : ℕ := 0x20000000000000000020000000

theorem cellMask_eq : cellMask = mask 72 30 2 := by decide +kernel
theorem cellBias_eq : cellBias = 2^29+2^72*2^29 := by decide +kernel

/-- The entry `k` of a packed row, centred. -/
noncomputable def cell (s : ℝ) (x k : ℕ) : ℝ :=
  real s 72 2 (x/(2^104)^k%2^104) - real s 72 2 cellBias

noncomputable def cellsOk (K x : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun _ go x =>
    Nat.beq (Nat.land (Nat.mod x (2^104)) cellMask) 0 && force (Nat.div x (2^104)) go) K x

/-- Sums and inner products of packed rows. -/
noncomputable def total (K x a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a) (fun _ go x a =>
    force (Nat.div x (2^104)) fun x' => force (Nat.add a (Nat.mod x (2^104))) fun a => go x' a) K x a

noncomputable def cross (K x y a : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ a => a) (fun _ go x y a =>
    force (Nat.div x (2^104)) fun x' => force (Nat.div y (2^104)) fun y' =>
      force (Nat.add a (Nat.mul (Nat.mod x (2^104)) (Nat.mod y (2^104)))) fun a => go x' y' a) K x y a

theorem cellsOk_succ : cellsOk (K+1) x =
    (Nat.beq (Nat.land (x%2^104) cellMask) 0 && cellsOk K (x/2^104)) := by
  simp only [cellsOk,force_eq]; rfl
theorem total_succ (a : ℕ) : total (K+1) x a = total K (x/2^104) (a+x%2^104) := by
  simp only [total,force_eq]; rfl
theorem cross_succ (a : ℕ) : cross (K+1) x y a =
    cross K (x/2^104) (y/2^104) (a+(x%2^104)*(y%2^104)) := by
  simp only [cross,force_eq]; rfl

abbrev cellSum : ℕ := 2*2^30

theorem cell_val (s : ℝ) (h : Nat.beq (Nat.land (x%2^104) cellMask) 0 = true) :
    Val s gap cellSum (x%2^104 : ℕ) (real s 72 2 (x%2^104)) := by
  refine (word s ?_).weaken (lanes_sum (by norm_num) 2 _ (cellMask_eq ▸ Nat.eq_of_beq_eq_true h))
  exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))

theorem bias_val (s : ℝ) : Val s gap cellSum cellBias (real s 72 2 cellBias) :=
  (word s (by decide +kernel)).weaken (by decide +kernel)

theorem total_val (s : ℝ) : ∀ K x a : ℕ, ∀ {u : ℝ} {c : ℕ}, cellsOk K x = true → Val s gap c a u →
    ∃ v, Val s gap (c+K*cellSum) (total K x a) (u+v) ∧
      v = ∑ k : Fin K, real s 72 2 (x/(2^104)^k.val%2^104)
  | 0,_,_,_,_,_,h => ⟨0,by simpa [total] using h,by simp⟩
  | K+1,x,a,u,c,ok,h => by
    rw [cellsOk_succ,Bool.and_eq_true] at ok
    have q := h.add (cell_val s ok.1)
    obtain ⟨v,hv,e⟩ := total_val s K (x/2^104) (a+x%2^104) ok.2 (by exact_mod_cast q)
    refine ⟨real s 72 2 (x%2^104)+v,?_,?_⟩
    · rw [total_succ,← add_assoc]; exact hv.weaken (by rw [Nat.add_mul]; omega)
    · rw [Fin.sum_univ_succ,e]
      congr 1
      · simp
      · exact sum_congr rfl fun k _ => by rw [Fin.val_succ,Nat.div_div_eq_div_mul,← pow_succ' (2^104)]

theorem cross_val (s : ℝ) : ∀ K x y a : ℕ, ∀ {u : ℝ} {c : ℕ}, cellsOk K x = true →
    cellsOk K y = true → Val s gap c a u →
    ∃ v, Val s gap (c+K*(cellSum*cellSum)) (cross K x y a) (u+v) ∧
      v = ∑ k : Fin K, real s 72 2 (x/(2^104)^k.val%2^104)*real s 72 2 (y/(2^104)^k.val%2^104)
  | 0,_,_,_,_,_,_,_,h => ⟨0,by simpa [cross] using h,by simp⟩
  | K+1,x,y,a,u,c,ok,ok',h => by
    rw [cellsOk_succ,Bool.and_eq_true] at ok ok'
    have q := h.add ((cell_val s ok.1).mul (cell_val s ok'.1))
    obtain ⟨v,hv,e⟩ := cross_val s K (x/2^104) (y/2^104) (a+(x%2^104)*(y%2^104)) ok.2 ok'.2
      (by exact_mod_cast q)
    refine ⟨real s 72 2 (x%2^104)*real s 72 2 (y%2^104)+v,?_,?_⟩
    · rw [cross_succ,← add_assoc]; exact hv.weaken (by rw [Nat.add_mul]; omega)
    · rw [Fin.sum_univ_succ,e]
      congr 1
      · simp
      · exact sum_congr rfl fun k _ => by simp only [Fin.val_succ,Nat.div_div_eq_div_mul,← pow_succ' (2^104)]

variable (Q : Load) (w : ℕ → ℕ)

/-- One entry of a Gram block. The factor two is needed off the diagonal. -/
noncomputable def pairOk (o K : ℕ) (r : ℕ → ℕ) (i j : ℕ) : Bool :=
  force (r i) fun x => force (r j) fun y => force (Bool.rec 2 1 (Nat.beq i j)) fun t =>
    Nat.beq (spread Q.w 3 (w (o+(tri i+j))) gap + t*(cellBias*(total K x 0+total K y 0)))
      (t*(cross K x y 0+K*(cellBias*cellBias)) + spread Q.w 3 Q.bias gap)

noncomputable def rowOk (o K : ℕ) (r : ℕ → ℕ) (i : ℕ) : Bool :=
  cellsOk K (r i) && every (pairOk Q w o K r i) 0 (i+1)

variable {Q w}

theorem spread_val (s : ℝ) (B w l a : ℕ) {c : ℕ} (h : spread w l a 1 ≤ c) :
    Val s B c (spread w l a B : ℕ) (real s w l a) := by
  obtain ⟨F,e,q⟩ := real_law s w l a
  exact ⟨F,0,by simp [e],by simp [q],by simpa [← e] using h⟩

theorem pair_eq {r : ℕ → ℕ} (q : Load.Ok Q) (hK : K ≤ 64) (hw : Q.fits (w (o+(tri i+j))) = true)
    (a : cellsOk K (r i) = true) (b : cellsOk K (r j) = true) (h : pairOk Q w o K r i j = true) :
    Q.value s (w (o+(tri i+j))) = (if i = j then 1 else 2) *
      ∑ k : Fin K, cell s (r i) k * cell s (r j) k := by
  obtain ⟨t,ht,t2⟩ : ∃ t : ℕ, (Bool.rec 2 1 (Nat.beq i j) : ℕ) = t ∧
      t = if i = j then 1 else 2 := by
    refine ⟨_,rfl,?_⟩
    by_cases e : i = j
    · subst e; simp
    · have : Nat.beq i j = false := by
        rw [Bool.eq_false_iff]; intro h; exact e (Nat.eq_of_beq_eq_true h)
      simp [this,e]
  simp only [pairOk,force_eq,ht] at h
  have e := Nat.eq_of_beq_eq_true h
  have zero : Val s gap 0 (0:ℕ) 0 := by simpa using Val.nat (s := s) (B := gap) 0
  obtain ⟨u,hu,eu⟩ := total_val s K (r i) 0 a zero
  obtain ⟨v,hv,ev⟩ := total_val s K (r j) 0 b zero
  obtain ⟨z,hz,ez⟩ := cross_val s K (r i) (r j) 0 a b zero
  have H := bias_val s
  have T := Val.nat (s := s) (B := gap) t
  have W := spread_val s gap Q.w 3 (w (o+(tri i+j))) (Load.fits_sum q hw).2
  have J := spread_val s gap Q.w 3 Q.bias (Load.bias_sum q)
  have left := W.add (T.mul (H.mul (hu.add hv)))
  have right := (T.mul (hz.add ((Val.nat (s := s) (B := gap) K).mul (H.mul H)))).add J
  have cast : ((spread Q.w 3 (w (o+(tri i+j))) gap : ℕ):ℤ)+(t:ℕ)*((cellBias:ℕ)*((total K (r i) 0:ℕ)+
      (total K (r j) 0:ℕ))) = (t:ℕ)*((cross K (r i) (r j) 0:ℕ)+(K:ℕ)*((cellBias:ℕ)*(cellBias:ℕ)))+
      (spread Q.w 3 Q.bias gap:ℕ) := by exact_mod_cast e
  rw [cast] at left
  have tl : t ≤ 2 := by rw [t2]; split <;> norm_num
  have pk : 3*2^(Q.k+1) ≤ 3*2^65 := by
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_)
    have := q.k64; omega
  have r1 : t*(cellSum*(0+K*cellSum+(0+K*cellSum))) ≤ 2*(cellSum*(0+64*cellSum+(0+64*cellSum))) := by
    gcongr
  have r2 : t*(0+K*(cellSum*cellSum)+K*(cellSum*cellSum)) ≤
      2*(0+64*(cellSum*cellSum)+64*(cellSum*cellSum)) := by gcongr
  have := left.unique right (by
    refine lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add pk r1) (Nat.add_le_add r2 pk)) ?_
    decide +kernel)
  have sums : ∑ k : Fin K, cell s (r i) k * cell s (r j) k =
      z - real s 72 2 cellBias*(u+v) + K*(real s 72 2 cellBias*real s 72 2 cellBias) := by
    rw [eu,ev,ez,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    have : (K:ℝ)*(real s 72 2 cellBias*real s 72 2 cellBias) =
        ∑ _k : Fin K, real s 72 2 cellBias*real s 72 2 cellBias := by simp
    rw [this,← sum_add_distrib]
    exact sum_congr rfl fun k _ => by simp only [cell]; ring
  have tr : (t:ℝ) = if i = j then 1 else 2 := by rw [t2]; split <;> simp
  rw [← tr,sums,Load.value]
  linear_combination this

theorem block {r : ℕ → ℕ} (q : Load.Ok Q) (hK : K ≤ 64) (hw : ∀ i, Q.fits (w i) = true)
    (h : every (rowOk Q w o K r) 0 d = true) :
    ∃ R, Represents (fun i => Q.value s (w i)) o d R := by
  refine represents (K := Fin K) (fun i k => cell s (r i.val) k) fun i j l => ?_
  have a := every_at h i.isLt
  have b := every_at h j.isLt
  simp only [rowOk,Bool.and_eq_true] at a b
  have ok := every_at a.2 (Nat.lt_succ_of_le (show j.val ≤ i.val from l))
  rw [pair_eq q hK (hw _) a.1 b.1 ok]
  rcases eq_or_lt_of_le l with e | e
  · subst e; simp [triangular,gram]
  · have ne : i.val ≠ j.val := fun q => e.ne' (Fin.ext q)
    simp [triangular,gram,e,ne]

/-- Every block is a checked Gram block or is identically zero. -/
def walk (Q : Load) (w dim : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | o, d::ds => (Nat.beq (dim o) d ||
      every (fun i => Nat.beq (w i) Q.bias) o (tri d)) &&
      walk Q w dim (o+tri d) ds

theorem walked {dim : ℕ → ℕ}
    (g : ∀ o, dim o ≠ 0 → ∃ R, Represents (fun i => Q.value s (w i)) o (dim o) R) :
    ∀ (ds : List ℕ) (o : ℕ), walk Q w dim o ds = true → Factored (fun i => Q.value s (w i)) o ds
  | [],_,_ => trivial
  | d::ds,o,h => by
    simp only [walk,Bool.and_eq_true,Bool.or_eq_true] at h
    refine ⟨?_,walked g ds _ h.2⟩
    rcases h.1 with e | e
    · have e := Nat.eq_of_beq_eq_true e
      rcases Nat.eq_zero_or_pos d with z | z
      · subst z
        exact represents_zero fun i hi => absurd hi (by simp [tri])
      · rw [← e]; exact g o (by omega)
    · refine represents_zero fun i hi => Load.value_blank ?_
      rw [every,List.all_eq_true] at e
      exact e _ (by rw [List.mem_range'_1]; omega)

#print axioms Load.abs_value
#print axioms block
#print axioms walked
end Erdos1020.LowLine
