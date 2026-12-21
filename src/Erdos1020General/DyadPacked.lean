import Erdos1020General.DyadSite

/-! Correctness of the integer product including a bound for every carry. -/

namespace Erdos1020.Dyad
variable {K α β : Type} {n i j k d e s : ℕ} {u v x y : ℝ}

variable {g : Grid} {t : Site g} {a b : Packed} {l r : Digits}

def Rep (t : Site g) (d : ℕ) (p : Packed) (x : ℝ) :=
  ∃ l, Fits g d l ∧ p.z = code l ∧ size l ≤ p.bound ∧ eval t.mon l = x

theorem code_append (l r : Digits) : code (l++r) = code l + code r := by
  induction l with
  | nil => simp [code]
  | cons a l ih => rcases a with ⟨i,z⟩; simp [code,ih,add_assoc]

theorem size_append (l r : Digits) : size (l++r) = size l + size r := by
  induction l with
  | nil => simp [size]
  | cons a l ih => rcases a with ⟨i,z⟩; simp [size,ih,add_assoc]

namespace Rep

theorem relax (h : Rep t d a x) (q : a.z = b.z) (bnd : a.bound ≤ b.bound)
    (level : d ≤ e) : Rep t e b x := by
  obtain ⟨l,h1,h2,h3,h4⟩ := h
  exact ⟨l,fun p hp => (h1 p hp).trans level,q.symm.trans h2,h3.trans bnd,h4⟩

theorem weaken (h : Rep t d a x) (v : d ≤ e) : Rep t e a x :=
  h.relax rfl le_rfl v

theorem of_digits (h : Fits g d l) (t : Site g) : Rep t d (Packed.fromDigits l) (eval t.mon l) :=
  ⟨l,h,rfl,le_rfl,rfl⟩

theorem zero (t : Site g) (d : ℕ) : Rep t d Packed.zero 0 :=
  ⟨[],by simp [Fits],rfl,le_rfl,by simp [eval]⟩

theorem atom (t : Site g) (a : ℤ) (h : degree g.step i ≤ d) :
    Rep t d (Packed.atom i a) ((a:ℝ) * t.mon i) := by
  refine ⟨[(i,a)],?_,?_,?_,?_⟩
  · simpa [Fits] using h
  · simp [Packed.atom,code]
  · simp [Packed.atom,size]
  simp [eval]

theorem scalar (t : Site g) (a : ℤ) (d : ℕ) : Rep t d (Packed.scalar a) (a:ℝ) := by
  simpa [Packed.scalar,Packed.atom] using
    atom t a (show degree g.step 0 ≤ d by simp [degree])

theorem add (h : Rep t d a x) (q : Rep t d b y) : Rep t d (a.add b) (x+y) := by
  obtain ⟨l,u,v,p,hx⟩ := h
  obtain ⟨r,k,m,f,hy⟩ := q
  exact ⟨l++r,fun i hi => (List.mem_append.mp hi).elim (u _) (k _),
    by simp [Packed.add,code_append,v,m],
    by rw [size_append]; exact add_le_add p f, by rw [eval_append,hx,hy]⟩

theorem atom_product (t : Site g) (v : g.step = 1 ∨ d+e < g.step)
    (hi : degree g.step i ≤ d) (z : ℤ) (r : Digits) (hr : Fits g e r) :
    Rep t (d+e) ((Packed.atom i z).mul (Packed.fromDigits r))
      ((z * t.mon i) * eval t.mon r) := by
  induction r with
  | nil =>
    simp only [eval,mul_zero]
    apply (zero t (d+e)).relax _ (Nat.zero_le _) le_rfl
    simp [Packed.mul,Packed.fromDigits,code,Packed.zero]
  | cons p r ih =>
    rcases p with ⟨j,w⟩
    have hj : degree g.step j ≤ e := hr _ List.mem_cons_self
    have rest := ih fun i e => hr i (List.mem_cons_of_mem _ e)
    have h := atom t (z*w) (t.degree_add v hi hj)
    rw [t.mon_add v hi hj,Int.cast_mul] at h
    rw [eval,mul_add]
    rw [show (z:ℝ) * t.mon i * ((w:ℝ) * t.mon j) =
      (z:ℝ)*w*(t.mon i*t.mon j) by ring]
    apply (h.add rest).relax _ _ le_rfl
    · simp [Packed.add,Packed.atom,Packed.mul,Packed.fromDigits,code_cons,Int.shiftLeft_eq,
        base,pow_add,pow_mul,Nat.mul_add]
      ring
    simp [Packed.add,Packed.atom,Packed.mul,Packed.fromDigits,size,Int.natAbs_mul,mul_add]

theorem product (h : Rep t d a x) (q : Rep t e b y)
    (v : g.step = 1 ∨ d+e < g.step) : Rep t (d+e) (a.mul b) (x*y) := by
  obtain ⟨l,u,ae,am,rfl⟩ := h
  obtain ⟨r,k,be,bm,rfl⟩ := q
  have aux (l : Digits) (hl : Fits g d l) :
      Rep t (d+e) ((Packed.fromDigits l).mul (Packed.fromDigits r))
        (eval t.mon l * eval t.mon r) := by
    induction l with
    | nil =>
      simp only [eval,zero_mul]
      apply (zero t (d+e)).relax _ (Nat.zero_le _) le_rfl
      simp [Packed.zero,Packed.fromDigits,Packed.mul,code]
    | cons p l ih =>
      rcases p with ⟨i,z⟩
      have t1 := atom_product t v (show degree g.step i ≤ d from hl _ List.mem_cons_self) z r k
      have t2 := ih fun i e => hl i (List.mem_cons_of_mem _ e)
      rw [eval,add_mul]
      apply (t1.add t2).relax _ _ le_rfl
      · simp [Packed.add,Packed.atom,Packed.mul,Packed.fromDigits,code,add_mul]
      simp [Packed.add,Packed.atom,Packed.mul,Packed.fromDigits,size,add_mul]
  refine (aux l u).relax ?_ ?_ le_rfl
  · simp [Packed.fromDigits,Packed.mul,ae,be]
  exact Nat.mul_le_mul am bm

theorem times (h : Rep t d a x) (z : ℤ) : Rep t d (a.times z) (x * z) := by
  obtain ⟨l,hl,e,b,rfl⟩ := h
  refine ⟨l.map (fun p => (p.1,p.2*z)),?_,?_,?_,?_⟩
  · intro p hp; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp; exact hl q hq
  · rw [Packed.times]
    simp only [e]
    clear hl b e
    induction l with
    | nil => simp [code]
    | cons p l ih =>
      rcases p with ⟨i,c⟩
      rw [List.map_cons,code_cons,code_cons,add_mul,ih]
      ring
  · apply le_trans _ (Nat.mul_le_mul_right z.natAbs b)
    clear hl b e
    induction l with
    | nil => simp [size]
    | cons p l ih =>
      rcases p with ⟨i,c⟩
      rw [List.map_cons,size,size,add_mul,Int.natAbs_mul]
      exact add_le_add le_rfl ih
  clear hl b e
  induction l with
  | nil => simp [eval]
  | cons p l ih =>
    rcases p with ⟨i,c⟩
    rw [List.map_cons,eval,eval,add_mul,ih,Int.cast_mul]
    ring

theorem neg (h : Rep t d a x) : Rep t d a.neg (-x) := by
  have b := h.times (-1)
  simp only [Int.cast_neg,Int.cast_one,mul_neg_one] at b
  apply b.relax _ _ le_rfl <;> simp [Packed.times,Packed.neg]

theorem bound (h : Rep t d a x) : |x| ≤ a.bound := by
  obtain ⟨l,_,_,e,rfl⟩ := h
  exact (t.bound l).trans (by exact_mod_cast e)

theorem read (h : Rep t d a x) (ok : a.safe = true) :
    eval t.mon (a.read g.step d) = x := by
  obtain ⟨l,hl,e,b,rfl⟩ := h
  rw [Packed.read,e,unpack_chunks (b.trans_lt (of_decide_eq_true ok)) (t.limit hl)]
  simp

end Rep

#print axioms Rep.atom_product
#print axioms Rep.product
#print axioms Rep.times
#print axioms Rep.neg
#print axioms Rep.read
end Erdos1020.Dyad
