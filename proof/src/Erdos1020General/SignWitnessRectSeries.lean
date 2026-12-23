import Erdos1020General.SignWitnessRectCoeff
import Erdos1020General.SignWitnessRectInverse
import Erdos1020General.SignWitnessSeriesCorner

/-! The recurrences behind the corner parameters, computed on words. An
operation returns zero when one of its side conditions fails, and any
other result denotes the exact frozen value. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Rect
open Erdos1020.Dyad Finset Replay

abbrev corner : Grid := ⟨15,6⟩

/-- Wide words keep their coefficients in the slots of the verifier. -/
def wideBall (w : ℕ) : Ball := biased valueBias (Nat.shiftRight w 456) (normOf w) (errOf w)

def Good (w : ℕ) (b : Ball) : Prop := w ≠ 0 → b = wideBall w

def fields3 (e b r : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul e (2^256)) b) (2^200)) r

def make (ok : Bool) (e b r : ℕ) : ℕ :=
  force (fun e => force (fun b => force (fun r => Bool.rec (motive := fun _ => ℕ) 0 (fields3 e b r)
    (and ok (and (Nat.ble (Nat.succ b) (2^256)) (Nat.ble (Nat.succ r) (2^200))))) r) b) e

theorem read_fields {e b r : ℕ} (hb : b < 2^256) (hr : r < 2^200) :
    wideBall (fields3 e b r) = biased valueBias e b r := by
  have h1 : fields3 e b r = (e*2^256+b)*2^200+r := rfl
  have a : errOf (fields3 e b r) = r := by
    rw [errOf_eq,h1,mul_comm _ (2^200),Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  have q : (fields3 e b r)/2^200 = e*2^256+b := by
    rw [h1,mul_comm _ (2^200),Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt hr,add_zero]
  have c : normOf (fields3 e b r) = b := by
    rw [normOf_eq,q,mul_comm _ (2^256),Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
  have d : Nat.shiftRight (fields3 e b r) 456 = e := by
    change (fields3 e b r) >>> 456 = e
    rw [Nat.shiftRight_eq_div_pow,show (2:ℕ)^456 = 2^200*2^256 by rw [← pow_add],
      ← Nat.div_div_eq_div_mul,q,mul_comm _ (2^256),Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hb,add_zero]
  rw [wideBall,a,c,d]

theorem make_good {ok : Bool} {e b r : ℕ} {B : Ball} (h : ok = true → B = biased valueBias e b r) :
    Good (make ok e b r) B := by
  intro n
  simp only [make,force_eq] at n ⊢
  generalize c : (ok && (Nat.ble (Nat.succ b) (2^256) && Nat.ble (Nat.succ r) (2^200))) = t at n ⊢
  cases t with
  | false => exact absurd rfl n
  | true =>
    simp only [Bool.and_eq_true] at c
    exact (h c.1).trans (read_fields (Nat.le_of_ble_eq_true c.2.1) (Nat.le_of_ble_eq_true c.2.2)).symm

def live (w : ℕ) : Bool := Nat.ble 1 w

theorem live_ne {w : ℕ} (h : live w = true) : w ≠ 0 :=
  Nat.pos_iff_ne_zero.mp (Nat.le_of_ble_eq_true h)

def ofWord (w : ℕ) : ℕ := force (fun w => make true (slots w) (normOf w) (errOf w)) w

theorem word_good (w : ℕ) : Good (ofWord w) (ballAt w) := by
  rw [ofWord,force_eq]; exact make_good fun _ => rfl

def sameWord (x w : ℕ) : Bool := force (fun x => and (live x) (Nat.beq x (ofWord w))) x

theorem same_word {x w : ℕ} {B : Ball} (g : Good x B) (h : sameWord x w = true) : B = ballAt w := by
  rw [sameWord,force_eq,Bool.and_eq_true] at h
  have e := Nat.eq_of_beq_eq_true h.2
  have n := live_ne h.1
  rw [g n,e]
  exact (word_good w (e ▸ n)).symm

/-! Operations. -/

def scaled (a : ℕ) : ℕ := Nat.shiftRight a 192

def roundWide (ok : Bool) (loss u : ℕ) (k : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  force (fun p => force (fun s =>
    force (fun main => force (fun low =>
      k (scaled (Nat.sub (Nat.add (Nat.land u keepHigh) raisedBias) topKeep))
        (scaled (Nat.sub (Nat.add main low) (Nat.mul 2 (Nat.mod (Nat.land p keepLow) (2^448-1)))))
        (Nat.div (Nat.add (Nat.add loss (Nat.add low (Nat.sub (Nat.mod s (2^448-1)) main)))
          (2^192-1)) (2^192)))
      (Nat.mod (Nat.land u keepLow) (2^448-1))) (Nat.mod (Nat.land s keep) (2^448-1)))
    (spanOf top u p)) (above 448 top u)

/-- Candidate fields of a product. The rounding test then decides. -/
def mulW (a b : ℕ) : ℕ :=
  force (fun a => force (fun b => force (fun ae => force (fun be => force (fun u =>
    roundWide true (lossOf (normOf a) (errOf a) (normOf b) (errOf b)) u fun e n r =>
      force (fun e => force (fun n => force (fun r =>
        make (and (live a) (and (live b) (productOK ae (normOf a) (errOf a) be (normOf b) (errOf b) e n r)))
          e n r) r) n) e)
    (Nat.sub (Nat.add (Nat.mul ae be) productBias) (Nat.mul valueBias (Nat.add ae be))))
    (Nat.shiftRight b 456)) (Nat.shiftRight a 456)) b) a

variable {a b : ℕ} {A B : Ball}

theorem mul_good (ha : Good a A) (hb : Good b B) : Good (mulW a b) (Ball.product corner A B) := by
  simp only [mulW,roundWide,force_eq]
  refine make_good fun h => ?_
  simp only [Bool.and_eq_true] at h
  rw [ha (live_ne h.1),hb (live_ne h.2.1)]
  exact product_eq h.2.2

def addW (a b : ℕ) : ℕ :=
  force (fun a => force (fun b => force (fun s =>
    make (and (live a) (and (live b) (Nat.ble valueBias s))) (Nat.sub s valueBias)
      (Nat.add (normOf a) (normOf b)) (Nat.add (errOf a) (errOf b)))
    (Nat.add (Nat.shiftRight a 456) (Nat.shiftRight b 456))) b) a

theorem add_biased {K x y s b c r t : ℕ} (hs : s = x+y) (h : K ≤ s) :
    (biased K x b r).add (biased K y c t) = biased K (s-K) (b+c) (r+t) := by
  rw [biased,biased,biased,Ball.add,Packed.add,Ball.mk.injEq,Packed.mk.injEq]
  refine ⟨⟨?_,rfl⟩,rfl,rfl⟩
  dsimp only
  rw [Nat.cast_sub h,hs]
  push_cast
  ring

theorem add_good (ha : Good a A) (hb : Good b B) : Good (addW a b) (A.add B) := by
  simp only [addW,force_eq]
  refine make_good fun h => ?_
  simp only [Bool.and_eq_true] at h
  rw [ha (live_ne h.1),hb (live_ne h.2.1)]
  exact add_biased rfl (Nat.le_of_ble_eq_true h.2.2)

/-- Multiplication by a natural number, and its negative. -/
def timesW (n a : ℕ) : ℕ :=
  force (fun a => force (fun n => force (fun s =>
    make (and (live a) (Nat.ble (Nat.mul n valueBias) s)) (Nat.sub s (Nat.mul n valueBias))
      (Nat.mul (normOf a) n) (Nat.mul (errOf a) n))
    (Nat.add (Nat.mul n (Nat.shiftRight a 456)) valueBias)) n) a

theorem times_biased {K x s n b r : ℕ} (hs : s = n*x+K) (h : n*K ≤ s) :
    (biased K x b r).times n = biased K (s-n*K) (b*n) (r*n) := by
  rw [biased,biased,Ball.times,Packed.times,Ball.mk.injEq,Packed.mk.injEq]
  refine ⟨⟨?_,by rw [Int.natAbs_natCast]⟩,by rw [Int.natAbs_natCast],rfl⟩
  dsimp only
  rw [Nat.cast_sub h,hs]
  push_cast
  ring

theorem times_good (n : ℕ) (ha : Good a A) : Good (timesW n a) (A.times n) := by
  simp only [timesW,force_eq]
  refine make_good fun h => ?_
  rw [Bool.and_eq_true] at h
  rw [ha (live_ne h.1)]
  exact times_biased rfl (Nat.le_of_ble_eq_true h.2)

def negW (a : ℕ) : ℕ :=
  force (fun a => force (fun e => make (and (live a) (Nat.ble e (Nat.add valueBias valueBias)))
    (Nat.sub (Nat.add valueBias valueBias) e) (normOf a) (errOf a)) (Nat.shiftRight a 456)) a

theorem neg_biased {K x b r : ℕ} (h : x ≤ K+K) :
    (biased K x b r).neg = biased K (K+K-x) b r := by
  rw [biased,biased,Ball.neg,Packed.neg,Ball.mk.injEq,Packed.mk.injEq]
  refine ⟨⟨?_,rfl⟩,rfl,rfl⟩
  dsimp only
  rw [Nat.cast_sub h]
  push_cast
  ring

theorem neg_good (ha : Good a A) : Good (negW a) A.neg := by
  simp only [negW,force_eq]
  refine make_good fun h => ?_
  rw [Bool.and_eq_true] at h
  rw [ha (live_ne h.1)]
  exact neg_biased (Nat.le_of_ble_eq_true h.2)

def subW (a b : ℕ) : ℕ := addW a (negW b)
theorem sub_good (ha : Good a A) (hb : Good b B) : Good (subW a b) (A.sub B) :=
  add_good ha (neg_good hb)

def widenW (k a : ℕ) : ℕ :=
  force (fun a => make (live a) (Nat.shiftRight a 456) (normOf a) (Nat.add (errOf a) k)) a

theorem widen_good (k : ℕ) (ha : Good a A) : Good (widenW k a) (A.widen k) := by
  simp only [widenW,force_eq]
  refine make_good fun h => ?_
  rw [ha (live_ne h)]
  rfl

def scalarW (n r : ℕ) : ℕ := make true (Nat.add valueBias n) n r

theorem scalar_good (n r : ℕ) : Good (scalarW n r) ⟨Packed.scalar n,r,true⟩ := by
  refine make_good fun _ => ?_
  rw [biased,Ball.mk.injEq,Packed.scalar]
  refine ⟨?_,rfl,rfl⟩
  rw [Packed.mk.injEq]
  refine ⟨?_,Int.natAbs_natCast n⟩
  have e : ((Nat.add valueBias n:ℕ):ℤ) = valueBias+n := Nat.cast_add _ _
  rw [e]
  ring

def zeroW : ℕ := scalarW 0 0
def oneW : ℕ := scalarW (2^192) 0

theorem zero_good : Good zeroW Make.zero := scalar_good 0 0
theorem one_good : Good oneW Make.one := scalar_good (2^192) 0

theorem beq_true_of {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a

def reciW (n : ℕ) : ℕ :=
  force (fun n => force (fun q => scalarW q (Bool.rec (motive := fun _ => ℕ) 1 0
    (Nat.beq (2^192) (Nat.mul q n)))) (Nat.div (2^192) n)) n

theorem reci_good (n : ℕ) : Good (reciW (n+1)) (Make.reci (n+1)) := by
  simp only [reciW,force_eq]
  have e : Make.reci (n+1) = ⟨Packed.scalar ((2^192/(n+1):ℕ):ℤ),
      Bool.rec (motive := fun _ => ℕ) 1 0 (Nat.beq (2^192) (Nat.mul (Nat.div (2^192) (n+1)) (n+1))),true⟩ := by
    rw [Make.reci,Ball.fraction,ite_eq_right (Nat.succ_ne_zero n)]
    have u : (1:ℤ) <<< precision = ((2^192:ℕ):ℤ) := by decide +kernel
    dsimp only
    rw [u,← Int.natCast_div,Ball.mk.injEq]
    refine ⟨rfl,?_,rfl⟩
    rw [← Nat.cast_mul]
    generalize 2^192 = U
    by_cases h : U = U/(n+1)*(n+1)
    · rw [ite_eq_left (by exact_mod_cast h)]
      rw [show Nat.beq U (Nat.mul (Nat.div U (n+1)) (n+1)) = true from beq_true_of h]
    · rw [ite_eq_right (by exact_mod_cast h)]
      rw [show Nat.beq U (Nat.mul (Nat.div U (n+1)) (n+1)) = false by
        rw [Bool.eq_false_iff]; exact fun q => h (Nat.eq_of_beq_eq_true q)]
  rw [e]
  exact scalar_good _ _

/-- Ten witness words: argument, reciprocal and the eight Newton steps. -/
def inverseW (t : ℕ → ℕ) (k a : ℕ) : ℕ :=
  force (fun a => force (fun j =>
    make (and (sameWord a (t j)) (inverseOK (t j) (t (Nat.add j 1)) ⟨t (Nat.add j 2),t (Nat.add j 3),
      t (Nat.add j 4),t (Nat.add j 5),t (Nat.add j 6),t (Nat.add j 7),t (Nat.add j 8),t (Nat.add j 9)⟩))
      (slots (t (Nat.add j 1))) (normOf (t (Nat.add j 1))) (errOf (t (Nat.add j 1)))) (Nat.mul 10 k)) a

theorem inverse_good (t : ℕ → ℕ) (k : ℕ) (ha : Good a A) :
    Good (inverseW t k a) (Ball.inverse corner A) := by
  simp only [inverseW,force_eq]
  refine make_good fun h => ?_
  rw [Bool.and_eq_true] at h
  rw [same_word ha h.1]
  exact (inverse_eq h.2).1

/-! The recurrences. `f` holds wide words. -/

def Lists (f : ℕ → ℕ) (F : Values) : Prop := ∀ i, Good (f i) (F i)

def totalW (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) zeroW (fun k r => addW r (force f k)) n

variable {f h : ℕ → ℕ} {F H : Values} {x : ℕ} {X : Ball}

theorem total_good (hf : Lists f F) (n : ℕ) : Good (totalW f n) (Make.total F n) := by
  induction n with
  | zero => exact zero_good
  | succ n ih =>
    change Good (addW (totalW f n) (force f n)) _
    rw [force_eq]
    exact add_good ih (hf n)

def powersW (y i : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) oneW (fun j _ => mulW (f j) y) i

theorem powers_good (hx : Good x X) (i : ℕ) (hf : Lists f F) :
    Good (powersW x i f) (Make.powers corner X i F) := by
  cases i with
  | zero => exact one_good
  | succ j => exact mul_good (hf j) hx

def geometricalW (r i : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) zeroW (fun j _ => mulW (addW oneW (f j)) r) i

theorem geometrical_good (hx : Good x X) (i : ℕ) (hf : Lists f F) :
    Good (geometricalW x i f) (Make.geometrical corner X i F) := by
  cases i with
  | zero => exact zero_good
  | succ j => exact mul_good (add_good one_good (hf j)) hx

def momentW (yp : ℕ → ℕ) (j : ℕ) (f : ℕ → ℕ) : ℕ :=
  mulW (subW oneW (totalW (fun a => timesW (Make.choose (Nat.succ j) a)
    (mulW (force yp (Nat.sub j a)) (f a))) j)) (reciW (Nat.succ j))

theorem moment_good (hh : Lists h H) (j : ℕ) (hf : Lists f F) :
    Good (momentW h j f) (Make.moment corner H j F) := by
  refine mul_good (sub_good one_good (total_good (fun a => ?_) j)) (reci_good j)
  rw [force_eq]
  exact times_good _ (mul_good (hh (j-a)) (hf a))

def signW (j a : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (negW a) a (Nat.beq (Nat.mod j 2) 0)

theorem sign_good (j : ℕ) (ha : Good a A) : Good (signW j a) (A.times ((-1:Int)^(j+1+1))) := by
  rw [signW]
  by_cases h : j%2 = 0
  · rw [show Nat.beq (Nat.mod j 2) 0 = true from beq_true_of h]
    have e : (-1:Int)^(j+1+1) = 1 := Even.neg_one_pow (by rw [Nat.even_iff]; omega)
    rw [e]
    have : A.times 1 = A := by simp [Ball.times,Packed.times]
    rw [this]
    exact ha
  · rw [show Nat.beq (Nat.mod j 2) 0 = false by
      rw [Bool.eq_false_iff]; exact fun q => h (Nat.eq_of_beq_eq_true q)]
    have e : (-1:Int)^(j+1+1) = -1 := Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
    rw [e]
    have : A.times (-1) = A.neg := by simp [Ball.times,Packed.times,Ball.neg,Packed.neg]
    rw [this]
    exact neg_good ha

def coeffW (f h : ℕ → ℕ) (j : ℕ) : ℕ :=
  mulW (signW j (mulW (force f (Nat.succ j)) (force h (Nat.succ j)))) (reciW (Nat.succ j))

theorem coeff_good (hf : Lists f F) (hh : Lists h H) (j : ℕ) :
    Good (coeffW f h j) (Make.coeff corner F H j) := by
  rw [coeffW,force_eq,force_eq]
  exact mul_good (sign_good j (mul_good (hf (j+1)) (hh (j+1)))) (reci_good j)

def mixedW (f h : ℕ → ℕ) (i : ℕ) : ℕ := mulW (f i) (force h (Nat.succ i))

theorem mixed_good (hf : Lists f F) (hh : Lists h H) : Lists (mixedW f h) (Series.mixed corner F H) := by
  intro i
  rw [mixedW,force_eq]
  exact mul_good (hf i) (hh (i+1))

def initialW (f : ℕ → ℕ) (n : ℕ) : ℕ := totalW (fun i => mulW (f i) (reciW (Nat.succ i))) n

theorem initial_good (hf : Lists f F) (n : ℕ) : Good (initialW f n) (Series.initial corner F n) :=
  total_good (fun i => mul_good (hf i) (reci_good i)) n

def polynomialW (x : ℕ) (f : ℕ → ℕ) (i q : ℕ) : ℕ := addW (f i) (mulW x q)

theorem polynomial_good (hx : Good x X) (hf : Lists f F) (i : ℕ) {q : ℕ} {Q : Ball} (hq : Good q Q) :
    Good (polynomialW x f i q) (Series.polynomial corner X F i Q) := add_good (hf i) (mul_good hx hq)

def exponentialW (x i q : ℕ) : ℕ := addW oneW (mulW (mulW x q) (reciW (Nat.succ i)))

theorem exponential_good (hx : Good x X) (i : ℕ) {q : ℕ} {Q : Ball} (hq : Good q Q) :
    Good (exponentialW x i q) (Series.exponential corner X i Q) :=
  add_good one_good (mul_good (mul_good hx hq) (reci_good i))

/-! Tables of stored words. -/

variable {w : ℕ → ℕ} {n i : ℕ}

def stored (n : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ := ofWord (clip n w i)

theorem stored_good (n : ℕ) (w : ℕ → ℕ) : Lists (stored n w) (Series.readAt n (balls w)) := by
  rw [Series.readAt,clip_get]
  exact fun i => word_good _

theorem word_at (w : ℕ → ℕ) (i : ℕ) : Good (ofWord (w i)) (balls w i) := word_good _

theorem every_from {f : ℕ → Bool} (h : Holds f i (i+n)) : Replay.every f i n = true := by
  rw [Replay.every,List.all_eq_true]
  intro k hk
  have := List.mem_range'_1.mp hk
  exact h k this.1 this.2

def rowOK (rule : ℕ → (ℕ → ℕ) → ℕ) (w : ℕ → ℕ) (i : ℕ) : Bool :=
  sameWord (rule i (stored i w)) (w i)

theorem table_words {R : Series.Rule} {rule : ℕ → (ℕ → ℕ) → ℕ}
    (good : ∀ i {f : ℕ → ℕ} {F : Values}, Lists f F → Good (rule i f) (R i F))
    (ok : Holds (rowOK rule w) 0 n) : Make.table R n = vec n (balls w) := by
  refine Series.table_eq (every_from fun i u v => ?_)
  change sameBall (R i (Series.readAt i (balls w))) (balls w i) = true
  rw [same_word (good i (stored_good i w)) (ok i u (by omega))]
  simp [sameBall,balls]

def backOK (step : ℕ → ℕ → ℕ) (w : ℕ → ℕ) (i : ℕ) : Bool :=
  sameWord (step i (ofWord (w (Nat.succ i)))) (w i)

theorem back_words {S : Series.Backwards} {step : ℕ → ℕ → ℕ}
    (good : ∀ i {q : ℕ} {Q : Ball}, Good q Q → Good (step i q) (S i Q))
    (ok : Holds (backOK step w) i (i+n)) : Replay.every (Series.back S (balls w)) i n = true := by
  refine every_from fun i u v => ?_
  change sameBall (S i (ballAt (w (i+1)))) (balls w i) = true
  rw [same_word (good i (word_good (w (i+1)))) (ok i u v)]
  simp [sameBall,balls]

theorem plain_words {rule : ℕ → ℕ} {G : Values} (good : Lists rule G)
    (ok : Holds (fun i => sameWord (rule i) (w i)) 0 n) :
    Replay.every (checkBall G (balls w)) 0 n = true := by
  refine every_from fun i u v => ?_
  rw [checkBall,same_word (good i) (ok i u (by omega))]
  simp [sameBall,balls]

/-! The closing divisions. -/

variable {y d D p : ℕ} {Y U V P : Ball}

def divW (t : ℕ → ℕ) (k a b : ℕ) : ℕ := mulW a (inverseW t k b)

theorem div_good (t : ℕ → ℕ) (k : ℕ) (ha : Good a A) (hb : Good b B) :
    Good (divW t k a b) (Make.div corner A B) := mul_good ha (inverse_good t k hb)

def denW (t : ℕ → ℕ) (k y d : ℕ) : ℕ := subW oneW (divW t k (mulW d y) (subW oneW y))

theorem den_good (t : ℕ → ℕ) (k : ℕ) (hy : Good y Y) (hd : Good d U) :
    Good (denW t k y d) (Make.den corner Y U) :=
  sub_good one_good (div_good t k (mul_good hd hy) (sub_good one_good hy))

/-- Reciprocals `k` to `k+3` of the witness table belong to one pair. -/
def packOK (t : ℕ → ℕ) (k x y d D p : ℕ) (out : ℕ → ℕ) (s : ℕ) : Bool :=
  force (fun l => force (fun h =>
    and (sameWord (divW t (Nat.add k 1) d l) (out s)) <|
    and (sameWord (divW t (Nat.add k 2) D h) (out (Nat.add s 1))) <|
    sameWord (divW t (Nat.add k 3) (mulW (mulW (subW oneW (mulW x y)) x) p) (mulW l h))
      (out (Nat.add s 2))) (denW t k y D)) (denW t k y d)

theorem pack_words {t out : ℕ → ℕ} {k s : ℕ} (hx : Good x X) (hy : Good y Y) (hd : Good d U)
    (hD : Good D V) (hp : Good p P) (ok : packOK t k x y d D p out s = true) :
    Make.pack corner X Y U V P = (balls out s,balls out (s+1),balls out (s+2)) := by
  simp only [packOK,force_eq,Bool.and_eq_true] at ok
  obtain ⟨a,b,c⟩ := ok
  have l := den_good t k hy hd
  have h := den_good t k hy hD
  refine Prod.ext (same_word (div_good t (k+1) hd l) a)
    (Prod.ext (same_word (div_good t (k+2) hD h) b) (same_word (div_good t (k+3) ?_ ?_) c))
  · exact mul_good (mul_good (sub_good one_good (mul_good hx hy)) hx) hp
  · exact mul_good l h

def finishOK (t : ℕ → ℕ) (k x y d h z q : ℕ) (out : ℕ → ℕ) (s : ℕ) : Bool :=
  force (fun D => force (fun p => packOK t k x y d D p out s) (mulW (mulW d h) q))
    (mulW d (addW oneW (mulW z q)))

theorem finish_words {t out : ℕ → ℕ} {k s : ℕ} {z q h : ℕ} {Z Q H : Ball} (hx : Good x X)
    (hy : Good y Y) (hd : Good d U) (hh : Good h H) (hz : Good z Z) (hq : Good q Q)
    (ok : finishOK t k x y d h z q out s = true) :
    Series.finishPair corner X Y U H Z Q = (balls out s,balls out (s+1),balls out (s+2)) := by
  simp only [finishOK,force_eq] at ok
  exact pack_words hx hy hd (mul_good hd (add_good one_good (mul_good hz hq)))
    (mul_good (mul_good hd hh) hq) ok


def inputsOf (p : ℕ → ℕ) : Inputs :=
  ⟨ballAt (p 0),ballAt (p 1),ballAt (p 2),ballAt (p 3),ballAt (p 4),ballAt (p 5),ballAt (p 6)⟩

theorem join_words {t p : ℕ → ℕ} {k x y s : ℕ} {l r : ℕ → ℕ}
    (same : and (Nat.beq (p 0) x) (and (Nat.beq (p 1) y) (and (Nat.beq (p 2) (l s))
      (and (Nat.beq (p 3) (l (s+1))) (and (Nat.beq (p 4) (r s)) (Nat.beq (p 5) (r (s+1))))))) = true)
    (gap : sameWord (divW t k (ofWord (l (s+2))) (subW oneW (mulW (ofWord x) (ofWord y)))) (p 6) = true) :
    Make.join corner (ballAt x) (ballAt y) (balls l s,balls l (s+1),balls l (s+2))
      (balls r s,balls r (s+1),balls r (s+2)) = inputsOf p := by
  simp only [Bool.and_eq_true] at same
  obtain ⟨a,b,c,d,e,f⟩ := same
  have g := same_word (div_good t k (word_good (l (s+2)))
    (sub_good one_good (mul_good (word_good x) (word_good y)))) gap
  rw [inputsOf,Nat.eq_of_beq_eq_true a,Nat.eq_of_beq_eq_true b,Nat.eq_of_beq_eq_true c,
    Nat.eq_of_beq_eq_true d,Nat.eq_of_beq_eq_true e,Nat.eq_of_beq_eq_true f,← g]
  rfl

end Erdos1020.Slice.SignWitness.Rect
end
