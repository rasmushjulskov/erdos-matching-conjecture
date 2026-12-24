import Erdos1020General.TriPsd

/-! The weights of the certificate, as integer polynomials in `x = 1/r`, and the
tests that are used in the free directions. -/

set_option linter.unusedSectionVars false
namespace Erdos1020.Tri

/-- Weights, constant coefficient first. Found by `notes/chord/tri3/search.py`. -/
def wts : Wt (List ℤ) :=
  ⟨[34787, 38826, 5789, 27075], [81905, -33081, 29171, -21435], [20521, -33325, 15772, 20796],
   [45870, 17249, -49261, 34481], [48644, 23208, -70678, 84568], [22792, -68631, 69129, -13193],
   [1024, -1719, -351], [-1758, -20024, 7034], [-9187, -44463, 20982, -46640],
   [4586, -1129, 26918], [2983, -12929, 20211, -3393], [3889, 16818, -3393],
   [-16106, 12546, -85955, -25710], [-305, -12196, 2601], [-50164, 77012, -23018, -44486],
   [8771, 7527, 16649], [-89997, 30197, -30671, 8242], [34491, -30340, 21925, -11186],
   [-12453, 51225, -86817, 13193], [3230, -12322, 7185], [-74582, 6130, -4191, 21435],
   [1464, 24140, -27018, 1177], [2403, -17689, 14921, -16266], [-26863, -48779, 46821, -46640],
   [25085, 19858, 11781, -26918], [19943, 6274, -35423, -25132], [-16329, 89198, -31663, -29448],
   [-82299, 80918, -64037, 13736], [77041, -36645, -23566], [17435, 1497, -12650], [3436], [32086],
   [12802], [62730, -2556, -13813, -8242], [13356, -33972, 74682]⟩

/-- Values that select the free directions. -/
structure Fre (A : Type) where
  (rf i1 i2 i3 : A)

section
variable {A V : Type} [Add A] [Mul A] [Neg A] [Add V] [SMul A V] (w : Wt A) (c : Sc A) (f : Fre A)

/-- The free directions, from the six coordinates. -/
def fill (y : Co V) : Co V :=
  let a : V := -(w.q2 + w.q2) • y.q + (-f.rf • dGH w c y + -f.rf • mGH w c y)
  let b : V := -(w.q2 + w.q2) • y.s + -f.rf • dGH w c y
  ⟨y.g, y.h, y.p, y.q, y.s, y.k,
    f.i1 • (-(w.q1 + w.q1) • y.p + -(c.D * f.rf) • dGG w y),
    f.i2 • (a + -(c.D * f.rf) • b), f.i2 • (b + -f.rf • a),
    f.i3 • (-(w.q3 + w.q3) • y.k + (-f.rf • mHH w c y + -f.rf • dHH w c y))⟩
end

noncomputable section
variable {A : Type} [Add A] [Mul A] [Neg A] [Zero A] [One A] {e : A → ℝ} (h : IsEv e)

def Fre.map {A B : Type} (e : A → B) (f : Fre A) : Fre B := ⟨e f.rf, e f.i1, e f.i2, e f.i3⟩
include h
theorem fill_eval (w : Wt A) (c : Sc A) (f : Fre A) (y : Co (Ve A)) (t : List ℝ) :
    (fill w c f y).map (fun v => dot e v.l t) =
      fill (w.map e) (c.map e) (f.map e) (y.map fun v => dot e v.l t) := by
  have a (u v : Ve A) : dot e (u+v).l t = dot e u.l t + dot e v.l t := dot_ladd h _ _ _
  have s (c : A) (v : Ve A) : dot e (c • v).l t = e c * dot e v.l t := dot_smul h _ _ _
  simp only [fill, dGG, dGH, mGH, dHH, mHH, a, s, h.add, h.mul, h.neg,
    Wt.map, Sc.map, Co.map, Fre.map, smul_eq_mul]
end
#print axioms fill_eval
end Erdos1020.Tri
