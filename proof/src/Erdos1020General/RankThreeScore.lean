import Erdos1020General.RankThreeGram
import Erdos1020General.SymbolBundle

/-! The score of each column, as a pair of polynomials with natural
coefficients. The sum of all charges is compared with the constant column in
one identity, so its sign holds for every matching parameter at least four. -/

open Finset
namespace Erdos1020.RankThree
open Polynomial Symbolic

variable {s x y : ℝ} {B k l c d w h i j n t u : ℕ} {f g f' g' : ℕ → ℕ}

/-- The functions `f` and `g` are polynomials whose difference is `x` at `s`. -/
def Duo (s : ℝ) (k c : ℕ) (f g : ℕ → ℕ) (x : ℝ) : Prop :=
  ∃ F G : ℕ[X], (∀ n, f n = F.eval n) ∧ (∀ n, g n = G.eval n) ∧ x = at_ s F - at_ s G ∧
    F.eval 1 + G.eval 1 ≤ c ∧ F.natDegree ≤ k ∧ G.natDegree ≤ k

namespace Duo

theorem zero : Duo s k c (fun _ => 0) (fun _ => 0) 0 := ⟨0,0,by simp⟩

theorem add (a : Duo s k c f g x) (b : Duo s k d f' g' y) :
    Duo s k (c+d) (fun n => f n + f' n) (fun n => g n + g' n) (x+y) := by
  obtain ⟨F,G,h1,h2,rfl,m,p,q⟩ := a; obtain ⟨H,K,h3,h4,rfl,m',p',q'⟩ := b
  exact ⟨F+H,G+K,by simp [h1,h3],by simp [h2,h4],by simp only [at_add]; ring,
    by simp only [eval_add]; omega,natDegree_add_le_of_degree_le p p',
    natDegree_add_le_of_degree_le q q'⟩

theorem mul (a : Duo s k c f g x) (b : Duo s l d f' g' y) : Duo s (k+l) (c*d)
    (fun n => f n * f' n + g n * g' n) (fun n => f n * g' n + g n * f' n) (x*y) := by
  obtain ⟨F,G,h1,h2,rfl,m,p,q⟩ := a; obtain ⟨H,K,h3,h4,rfl,m',p',q'⟩ := b
  refine ⟨F*H+G*K,F*K+G*H,by simp [h1,h2,h3,h4],by simp [h1,h2,h3,h4],
    by simp only [at_add,at_mul]; ring,?_,?_,?_⟩
  · simp only [eval_add,eval_mul]
    calc _ = (F.eval 1 + G.eval 1)*(H.eval 1 + K.eval 1) := by ring
      _ ≤ _ := Nat.mul_le_mul m m'
  · exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le p p') (natDegree_mul_le_of_le q q')
  · exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le p q') (natDegree_mul_le_of_le q p')

theorem weaken (a : Duo s k c f g x) (h : c ≤ d) : Duo s k d f g x := by
  obtain ⟨F,G,h1,h2,e,m,p⟩ := a; exact ⟨F,G,h1,h2,e,m.trans h,p⟩

theorem rep (a : Duo s k c f g x) (B : ℕ) : Rep s B k c ((f B : ℤ)-(g B : ℕ)) x := by
  obtain ⟨F,G,h1,h2,e,m,p⟩ := a; exact ⟨F,G,by rw [h1,h2],e,m,p⟩

theorem laws (a : Duo s k c f g x) : ∃ u v, Law s f u ∧ Law s g v ∧ x = u-v ∧ f 1 + g 1 ≤ c := by
  obtain ⟨F,G,h1,h2,e,m,-⟩ := a
  exact ⟨_,_,⟨F,h1,rfl⟩,⟨G,h2,rfl⟩,e,by rw [h1,h2]; exact m⟩

end Duo

theorem signed_duo (s : ℝ) (w h l a : ℕ) : Duo s (l-1) (l*2^w+l*h) (spread w l a)
    (fun n => bias n h l) (signed s w h l a) := by
  obtain ⟨F,e,p,q⟩ := spread_poly w l a
  obtain ⟨G,e',p',q'⟩ := bias_poly h l
  exact ⟨F,G,e,e',by rw [signed,(real_law s w l a).same ⟨F,e,rfl⟩,(bias_law s h l).same ⟨G,e',rfl⟩],
    Nat.add_le_add q q',p,p'⟩

def heap (w : ℕ → ℕ) (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::l => spread 80 5 (w i) n + heap w n l

abbrev sizeW : ℕ := 5*2^80+5*2^79
abbrev sizeA : ℕ := 28*2^128+28*2^127

theorem heap_duo (s : ℝ) (w : ℕ → ℕ) : ∀ l : List ℕ, Duo s 4 (l.length*sizeW) (fun n => heap w n l)
    (fun n => l.length * bias n (2^79) 5) (l.map (weight s w)).sum
  | [] => by simpa [heap] using (Duo.zero : Duo s 4 0 _ _ 0)
  | i::l => by
    have := (signed_duo s 80 (2^79) 5 (w i)).add (heap_duo s w l)
    have e : (i::l).length*sizeW = sizeW + l.length*sizeW := by rw [List.length_cons]; ring
    have q : (fun n => (i::l).length * bias n (2^79) 5) =
        fun n => bias n (2^79) 5 + l.length * bias n (2^79) 5 := by
      funext n; rw [List.length_cons]; ring
    rw [e,q]
    exact this

variable (w A : ℕ → ℕ)

def plusCol (n : ℕ) : List Bunch → ℕ
  | [] => 0
  | b::l => (if A b.id = 0 then 0 else heap w n b.rows * spread 128 28 (A b.id) n +
      b.rows.length * bias n (2^79) 5 * bias n (2^127) 28) + plusCol n l

def minusCol (n : ℕ) : List Bunch → ℕ
  | [] => 0
  | b::l => (if A b.id = 0 then 0 else heap w n b.rows * bias n (2^127) 28 +
      b.rows.length * bias n (2^79) 5 * spread 128 28 (A b.id) n) + minusCol n l

def cells : List Bunch → ℕ
  | [] => 0
  | b::l => b.rows.length + cells l

/-- Unused coefficients occur only with vanishing weights. -/
def tidy (N H : ℕ) (b : Bunch) : Bool :=
  Nat.blt b.id N && b.rows.all fun i => Nat.blt i H && (!(Nat.beq (A b.id) 0) || Nat.beq (w i) blank)

noncomputable def column (s : ℝ) (p : ℕ → ℝ) (l : List Bunch) : ℝ :=
  (l.map fun b => (b.rows.map (weight s w)).sum * p b.id).sum

variable {w A}

theorem column_duo {N H : ℕ} {p : ℕ → ℝ} {q : ℝ}
    (hp : ∀ i < N, A i ≠ 0 → p i * q = signed s 128 (2^127) 28 (A i)) : ∀ l : List Bunch,
    l.all (tidy w A N H) = true → Duo s 31 (cells l*(sizeW*sizeA)) (fun n => plusCol w A n l)
      (fun n => minusCol w A n l) (column w s p l * q)
  | [],_ => by simpa [plusCol,minusCol,column] using (Duo.zero : Duo s 31 _ _ _ 0)
  | b::l,ok => by
    simp only [List.all_cons,Bool.and_eq_true] at ok
    have r := column_duo hp l ok.2
    have ok := ok.1
    simp only [tidy,Bool.and_eq_true,List.all_eq_true] at ok
    have lt : b.id < N := by simpa [Nat.blt_eq] using ok.1
    have head : Duo s 31 (b.rows.length*(sizeW*sizeA))
        (fun n => if A b.id = 0 then 0 else heap w n b.rows * spread 128 28 (A b.id) n +
          b.rows.length * bias n (2^79) 5 * bias n (2^127) 28)
        (fun n => if A b.id = 0 then 0 else heap w n b.rows * bias n (2^127) 28 +
          b.rows.length * bias n (2^79) 5 * spread 128 28 (A b.id) n)
        ((b.rows.map (weight s w)).sum * p b.id * q) := by
      by_cases e : A b.id = 0
      · have z : (b.rows.map (weight s w)).sum = 0 := by
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
          have := (ok.2 i hi).2
          rw [e] at this
          exact weight_blank (by simpa using this)
        simp only [e,if_true,z,zero_mul]
        exact Duo.zero
      · simp only [e,if_false,mul_assoc,hp _ lt e]
        have := (heap_duo s w b.rows).mul (signed_duo s 128 (2^127) 28 (A b.id))
        simpa only [mul_assoc] using this
    have := head.add r
    have e : column w s p (b::l) * q = (b.rows.map (weight s w)).sum * p b.id * q +
        column w s p l * q := by
      simp only [column,List.map_cons,List.sum_cons]; ring
    rw [cells,Nat.add_mul,e]
    exact this

variable (w A) (cols : ℕ → List Bunch) (cap : ℕ → ℕ)

def packed (j : ℕ) : ℕ :=
  plusCol w A base (cols j) + bias base (2^383) 32 - minusCol w A base (cols j)

def charge (j n : ℕ) : ℕ := cap j * fold 384 (2^383) 32 (packed w A cols j) n

def colOk (N H j : ℕ) : Bool :=
  (cols j).all (tidy w A N H) && (Nat.ble (cells (cols j)) 1024 &&
    Nat.ble (minusCol w A base (cols j)) (plusCol w A base (cols j) + bias base (2^383) 32))

def stack (i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => charge w A cols cap i m + stack (i+1) n m

variable {w A cols cap}

theorem charged {N H : ℕ} {p : ℕ → ℝ} {q y : ℝ} (hs : 0 ≤ s)
    (hp : ∀ i < N, A i ≠ 0 → p i * q = signed s 128 (2^127) 28 (A i))
    (ok : colOk w A cols N H j = true) (hy : |y| ≤ cap j) :
    ∃ V, Law s (charge w A cols cap j) V ∧ charge w A cols cap j 1 ≤ cap j * (1024*(sizeW*sizeA)) ∧
      y * (column w s p (cols j) * q) ≤ V := by
  simp only [colOk,Bool.and_eq_true] at ok
  have small : cells (cols j)*(sizeW*sizeA) ≤ 1024*(sizeW*sizeA) :=
    Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true ok.2.1)
  have r := ((column_duo hp _ ok.1).weaken small).rep base
  obtain ⟨v,law,one,bd⟩ := r.fold (w := 384) (h := 2^383) (f := 32) (by decide +kernel)
    (by norm_num) (by decide +kernel) (packed w A cols j) (by
      rw [packed,Nat.cast_sub (Nat.le_of_ble_eq_true ok.2.2)]; push_cast; ring)
  refine ⟨_,(Law.const (cap j)).mul law,Nat.mul_le_mul_left _ one,?_⟩
  calc _ ≤ |y * (column w s p (cols j) * q)| := le_abs_self _
    _ = |y| * |column w s p (cols j) * q| := abs_mul _ _
    _ ≤ _ := mul_le_mul hy (bd hs) (abs_nonneg _) (Nat.cast_nonneg _)

theorem stacked {N H : ℕ} {p y : ℕ → ℝ} {q : ℝ} (hs : 0 ≤ s)
    (hp : ∀ i < N, A i ≠ 0 → p i * q = signed s 128 (2^127) 28 (A i)) : ∀ n i,
    (∀ j < n, colOk w A cols N H (i+j) = true) → (∀ j < n, |y (i+j)| ≤ cap (i+j)) →
    (∀ j < n, cap (i+j) ≤ 4096) →
    ∃ V, Law s (stack w A cols cap i n) V ∧ stack w A cols cap i n 1 ≤ n*(4096*(1024*(sizeW*sizeA))) ∧
      ∑ j ∈ range n, y (i+j) * (column w s p (cols (i+j)) * q) ≤ V
  | 0,i,_,_,_ => ⟨_,Law.const 0,by simp [stack],by simp⟩
  | n+1,i,ok,hy,hc => by
    have e (j : ℕ) : i+1+j = i+(j+1) := by omega
    obtain ⟨V,l,o,b⟩ := stacked hs hp n (i+1) (fun j hj => e j ▸ ok (j+1) (by omega))
      (fun j hj => e j ▸ hy (j+1) (by omega)) (fun j hj => e j ▸ hc (j+1) (by omega))
    obtain ⟨v,l',o',b'⟩ := charged (cap := cap) (y := y i) hs hp (ok 0 (by omega)) (hy 0 (by omega))
    refine ⟨_,l'.add l,?_,?_⟩
    · have c := Nat.mul_le_mul_right (1024*(sizeW*sizeA)) (hc 0 (by omega))
      simp only [Nat.add_zero] at c
      calc _ ≤ 4096*(1024*(sizeW*sizeA)) + n*(4096*(1024*(sizeW*sizeA))) :=
            Nat.add_le_add (o'.trans c) o
        _ = _ := by ring
    · rw [sum_range_succ']
      simp only [e] at b
      rw [add_comm]
      exact add_le_add b' b

#print axioms column_duo
#print axioms stacked
end Erdos1020.RankThree
