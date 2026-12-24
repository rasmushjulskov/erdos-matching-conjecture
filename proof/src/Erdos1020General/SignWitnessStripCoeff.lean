import Erdos1020General.SignWitnessStripForms

/-! Numerators and their coefficients. No numerator literal is stored:
the exact form enters the product test directly. -/

noncomputable section
namespace Erdos1020.Slice.SignWitness.Strip
open Rect
open Erdos1020.Dyad Finset Replay
open Erdos1020.Symbolic (Power Linear)

def oneWord : ℕ := Nat.add (Nat.mul (Nat.add valueTop (2^192)) (2^456)) (Nat.mul (2^192) (2^200))

theorem one_fit : Fits oneWord := fits_of (by decide +kernel)
theorem one_ball : ballAt oneWord = Ball.literal 1 := ball_eq (by decide +kernel)

/-- Bounded table access with the default value one. -/
def clip (n : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) oneWord (v i) (Nat.ble (Nat.succ i) n)

def balls (v : ℕ → ℕ) : Values := fun i => ballAt (v i)

theorem clip_lt {n i : ℕ} (v : ℕ → ℕ) (h : i < n) : clip n v i = v i := by
  rw [clip,show Nat.ble (Nat.succ i) n = true from Nat.ble_eq_true_of_le h]

theorem clip_ge {n i : ℕ} (v : ℕ → ℕ) (h : ¬ i < n) : clip n v i = oneWord := by
  have e : Nat.ble (Nat.succ i) n = false := by
    rw [Bool.eq_false_iff]; exact fun q => h (Nat.le_of_ble_eq_true q)
  rw [clip,e]

theorem clip_get (n : ℕ) (v : ℕ → ℕ) :
    Replay.get n (balls v) (Ball.literal 1) = balls (clip n v) := by
  funext i
  by_cases h : i < n
  · rw [Replay.get,ite_eq_left h,balls,balls,clip_lt v h]
  · rw [Replay.get,ite_eq_right h,balls,clip_ge v h,one_ball]

theorem clip_fit {n : ℕ} {v : ℕ → ℕ} (h : ∀ i < n, Fits (v i)) (i : ℕ) : Fits (clip n v i) := by
  by_cases q : i < n
  · rw [clip_lt v q]; exact h i q
  · rw [clip_ge v q]; exact one_fit

/-- Words selected by the outputs of a chain. -/
def named (m n : ℕ) (out word : ℕ → ℕ) : ℕ → ℕ :=
  clip m (fun i => clip (Nat.succ n) word (out i))

theorem named_get (m n : ℕ) (out word : ℕ → ℕ) :
    Replay.get m (pick n (balls word) out) (Ball.literal 1) = balls (named m n out word) := by
  have e : pick n (balls word) out = balls (fun i => clip (Nat.succ n) word (out i)) := by
    funext i
    exact congrFun (clip_get (n+1) word) (out i)
  rw [e,clip_get]
  rfl

/-- Numerators evaluated by a chain, without intermediate literals. -/
theorem forms_eq {g : Grid} {inputs : Inputs} {p : Array Power} {c : Chain}
    {n m k : ℕ} {l : Replay.Forms} {word out : ℕ → ℕ}
    (chain : c.evaluate g inputs.read = vec m (pick k (balls word) out)) :
    values g inputs ⟨p,vec n l⟩ c =
      vec n (fun i => Replay.form (balls (named m k out word)) (l i)) := by
  refine via_form chain ?_
  rw [Replay.every,List.all_eq_true]
  intro i _
  rw [checkBall,dotAt,named_get]
  simp [sameBall]

variable {word h c row : ℕ → ℕ} {i n m : ℕ}

def coeffOK (word row h c : ℕ → ℕ) (i : ℕ) : Bool :=
  force (fun t => force (fun p =>
    and (rowCheck t) <|
    and (fitOK (c i)) <|
    productOK (moves valueSteps (combine t p)) (normOf t) (errOf t)
      (slots (force h i)) (normOf (force h i)) (errOf (force h i))
      (slots (c i)) (normOf (c i)) (errOf (c i))) (posSum word (row i))) (absSum word (row i))

theorem coeff_eq (hf : ∀ i, Fits (word i)) (ok : coeffOK word row h c i = true) :
    Ball.product ⟨1,10⟩ (Replay.form (balls word) (terms (row i))) (ballAt (h i)) =
      ballAt (c i) ∧ Fits (c i) := by
  simp only [coeffOK,force_eq,Bool.and_eq_true] at ok
  obtain ⟨a,b,p⟩ := ok
  exact ⟨by rw [show balls word = fun i => ballAt (word i) from rfl,row_form hf a]; exact product_eq p,
    fits_of b⟩

theorem coeffs_every (hf : ∀ i, Fits (word i)) (ok : Holds (coeffOK word row h c) 0 n) :
    every (checkBall (fun i => Ball.product ⟨1,10⟩ (Replay.form (balls word) (terms (row i)))
      (balls h i)) (balls c)) 0 n = true := by
  apply Holds.every
  intro i a b
  change sameBall (Ball.product _ _ (ballAt (h i))) _ = true
  rw [(coeff_eq hf (ok i a b)).1]
  simp [sameBall,balls]

theorem coeffs_fit (hf : ∀ i, Fits (word i)) (ok : Holds (coeffOK word row h c) 0 n) :
    ∀ i < n, Fits (c i) := fun i b => (coeff_eq hf (ok i (Nat.zero_le _) b)).2


/-! Plain linear forms, for a direct comparison with other encodings. -/

def formOK (word row out : ℕ → ℕ) (i : ℕ) : Bool :=
  force (fun t => force (fun p =>
    and (rowCheck t) <|
    and (Nat.beq (coords (out i)) (combine t p)) <|
    and (Nat.beq (normOf (out i)) (normOf t)) (Nat.beq (errOf (out i)) (errOf t)))
    (posSum word (row i))) (absSum word (row i))

theorem form_every {out : ℕ → ℕ} (fit : Holds (fun i => fitOK (word i)) 0 m)
    (ok : Holds (formOK (clip m word) row out) 0 n) :
    every (checkBall (dotAt m (balls word) (fun i => terms (row i))) (balls out)) 0 n = true := by
  apply Holds.every
  intro i a b
  have h := ok i a b
  simp only [formOK,force_eq,Bool.and_eq_true] at h
  obtain ⟨h1,h2,h3,h4⟩ := h
  have hf := clip_fit fun i b => fits_of (fit i (Nat.zero_le _) b)
  have e : dotAt m (balls word) (fun i => terms (row i)) i = ballAt (out i) := by
    rw [dotAt,clip_get,show balls (clip m word) = fun i => ballAt (clip m word i) from rfl,
      row_form hf h1,ballAt,slots,Nat.eq_of_beq_eq_true h2,Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4]
  rw [checkBall,e]
  simp [sameBall,balls]

/-- Change bits of a single entry. This is only used to show that the
checks reject altered data. -/
def poke (f : ℕ → ℕ) (k d i : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (f i) (Nat.xor (f i) d) (Nat.beq i k)

end Erdos1020.Slice.SignWitness.Strip
end
