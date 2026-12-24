import Erdos1020General.StampValue

/-! No terms are sorted, cancelled or combined in these witnesses.
The witnesses occur only in proofs. -/

namespace Erdos1020.Stamp
open Symbolic

variable {l r : P} {w : Frame} {s : Point} {a b : Value} {x y : ℝ}

@[simp] theorem record_append (w : Frame) (l r : P) :
    record w (l++r) = record w l + record w r := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨i,v⟩
    rw [List.cons_append,record_cons,record_cons,ih,add_assoc]

@[simp] theorem mass_append (l r : P) :
    mass (l++r) = mass l + mass r := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨i,v⟩
    simp [ih,add_assoc]

theorem Rep.plus (h : Rep w s a x) (q : Rep w s b y) : Rep w s (a.plus b) (x+y) := by
  obtain ⟨l,c,t,u,rfl⟩ := h
  obtain ⟨r,d,h,v,rfl⟩ := q
  refine ⟨l++r,by simp [c,d,Value.plus],?_,?_,val_append _ _ _ _⟩
  · rw [mass_append]
    exact Nat.add_le_add t h
  intro p hp
  rcases List.mem_append.mp hp with g|g
  · exact (u _ g).hull_left
  exact (v _ g).hull_right

theorem Rep.neg (h : Rep w s a x) : Rep w s a.neg (-x) := by
  obtain ⟨l,c,t,u,rfl⟩ := h
  refine ⟨P.neg l,?_,?_,?_,P.eval_neg _ _⟩
  · suffices record w (P.neg l) = -record w l by rw [this,c]; rfl
    clear c t u
    induction l with
    | nil => simp [P.neg,Rules.minus]
    | cons p l ih =>
      rcases p with ⟨i,v⟩
      change record w ((i,-v)::P.neg l) = _
      rw [record_cons,ih,record_cons,neg_mul,neg_add]
  · suffices mass (P.neg l) = mass l by rw [this]; exact t
    clear c t u
    induction l with
    | nil => rfl
    | cons p l ih =>
      rcases p with ⟨i,v⟩
      change mass ((i,-v)::P.neg l) = _
      rw [mass_cons,ih,Int.natAbs_neg,mass_cons]
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  exact u z hz

def cross (l r : P) := l.flatMap (fun x => P.rules.timesEach x r)

theorem one_column (w : Frame) (i : Power) (v : ℤ) (r : P) :
    record w (P.rules.timesEach (i,v) r) = v*(radix:ℤ)^w.slot i * record w r ∧
    mass (P.rules.timesEach (i,v) r) = v.natAbs * mass r := by
  induction r with
  | nil => simp [Rules.timesEach]
  | cons p r ih =>
    rcases p with ⟨j,u⟩
    change record w ((i.join j,v*u)::P.rules.timesEach (i,v) r) = _ ∧
      mass ((i.join j,v*u)::P.rules.timesEach (i,v) r) = _
    rw [record_cons,w.slot_join,pow_add,ih.1,record_cons,mass_cons,
      Int.natAbs_mul,ih.2,mass_cons]
    constructor <;> ring

theorem cross_ok (w : Frame) (s : Point) (l r : P) :
    record w (cross l r) = record w l * record w r ∧
    mass (cross l r) = mass l * mass r ∧
    P.eval s (cross l r) = P.eval s l * P.eval s r := by
  induction l with
  | nil => simp [cross]
  | cons p l ih =>
    rcases p with ⟨i,v⟩
    have e := one_column w i v r
    have g : P.eval s (P.rules.timesEach (i,v) r) =
        (Power.atPoint s i * v) * P.eval s r := (P.correct s).timesEach _ _
    have z : cross ((i,v)::l) r = P.rules.timesEach (i,v) r ++ cross l r := rfl
    have app (a b : P) : P.eval s (a++b) = P.eval s a + P.eval s b := val_append _ _ _ _
    rw [z,record_append,mass_append,app,e.1,e.2,g,ih.1,ih.2.1,ih.2.2,record_cons,
        mass_cons,eval_cons]
    simp only [add_mul,and_self]

theorem Rep.times (h : Rep w s a x) (q : Rep w s b y) : Rep w s (a.times b) (x*y) := by
  obtain ⟨l,c,t,u,rfl⟩ := h
  obtain ⟨r,d,h,v,rfl⟩ := q
  obtain ⟨f,g,e⟩ := cross_ok w s l r
  refine ⟨cross l r,by rw [f,c,d]; rfl,?_,?_,e⟩
  · rw [g]
    exact Nat.mul_le_mul t h
  intro p hp
  obtain ⟨p1,hp1,he⟩ := List.mem_flatMap.mp hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
  exact (u p1 hp1).join (v z hz)

theorem Rep.same (h : Rep w s a x) (q : Rep w s b y)
    (e : (a.plus b.neg).clear w = true) : x = y :=
  sub_eq_zero.mp (h.plus q.neg |>.clear e)

#print axioms Rep.plus
#print axioms Rep.neg
#print axioms Rep.times
#print axioms Rep.same
end Erdos1020.Stamp
