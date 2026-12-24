import Erdos1020General.SignWitnessSeriesRecurrence

/-! Assemble a checked corner input from two independently replayed
logarithm, exponential and finite correction calculations. -/

namespace Erdos1020.Slice.SignWitness.Replay.Series
open Erdos1020.Dyad
open Erdos1020.Dyad.Make (one zero reci mul)

variable {n : ℕ} {g : Grid} {x y rx ry a b c e f h d z q : Ball}
    {yp moments gx gy coeffs : Values}

def readAt (k : ℕ) (v : Values) := get k v (Ball.literal 1)

def ratio (g : Grid) (x : Ball) := Ball.inverse g (one.sub x)

def mixed (g : Grid) (a x : Values) (i : ℕ) := mul g (a i) (x (i+1))

def initial (g : Grid) (u : Values) (n : ℕ) :=
  Make.total (fun i => mul g (u i) (reci (i+1))) n

theorem logs_eq
    (ix : ratio g x = rx) (iy : ratio g y = ry)
    (power : Make.table (Make.powers g y) (n+1) = vec (n+1) yp)
    (m : Make.table (Make.moment g (readAt (n+1) yp)) (n+1) = vec (n+1) moments)
    (geox : Make.table (Make.geometrical g rx) (n+1) = vec (n+1) gx)
    (geoy : Make.table (Make.geometrical g ry) (n+1) = vec (n+1) gy)
    (values : every (checkBall (Make.coeff g (readAt (n+1) moments) (readAt (n+1) gy))
      coeffs) 0 n = true)
    (sum : initial g (readAt (n+1) yp) (n+1) = a)
    (first : Make.horner g x (readAt n coeffs) 0 n = b)
    (second : Make.horner g x (mixed g (readAt n coeffs) (readAt (n+1) gx)) 0 n = c)
    (low : a.neg.add (mul g x b) = e) :
    Make.logs g x y n = (e,c) := by
  unfold readAt at m values sum first second
  unfold ratio at ix iy
  unfold mixed at second
  unfold initial at sum
  simp only [Make.logs,ix,iy,power,read_vec,m,geox,geoy]
  have array := balls values
  rw [show (List.range n).toArray.map (Make.coeff g (get (n+1) moments (Ball.literal 1))
      (get (n+1) gy (Ball.literal 1))) = vec n coeffs from array,read_vec,sum,first,second,low]

theorem exp_eq (test : (x.ok && x.data.safe && decide (Ball.norm g x ≤ 2*unit)) = true)
    (nest : Make.nest g x 0 60 = a) (last : a.widen 1 = d) : Make.exp g x = d := by
  rw [Make.exp,ite_eq_left test,nest,last]

def finishPair (g : Grid) (x y d h z q : Ball) :=
  let D := mul g d (one.add (mul g z q))
  Make.pack g x y d D (mul g (mul g d h) q)

def sameThree (u v : Make.Three) :=
  sameBall u.1 v.1 && sameBall u.2.1 v.2.1 && sameBall u.2.2 v.2.2

theorem three_eq {u v : Make.Three} (h : sameThree u v = true) : u = v := by
  rw [sameThree,Bool.and_eq_true,Bool.and_eq_true] at h
  exact Prod.ext (ball_eq h.1.1) (Prod.ext (ball_eq h.1.2) (ball_eq h.2))

theorem pair_eq {u : Make.Three} (log : Make.logs g x y 36 = (e,c))
    (exp : Make.exp g (e.widen (2^32)) = d) (high : c.widen (2^38) = h)
    (prod : mul g (mul g x x) h = z) (nest : Make.nest g z 1 23 = f)
    (tail : f.widen (2^12) = q) (result : finishPair g x y d h z q = u) :
    Make.pair g x y = u := by
  simp only [Make.pair,log,exp,high,prod,nest,tail]
  exact result

theorem corner_eq {u v : Make.Three} {p : Inputs}
    (prior : Make.prev g y = a) (left : Make.pair g x y = u)
    (right : Make.pair g x a = v) (out : Make.join g x y u v = p) :
    Make.corner g x y = p := by
  rw [Make.corner,prior,left,right,out]

#print axioms logs_eq
#print axioms exp_eq
#print axioms three_eq
#print axioms pair_eq
#print axioms corner_eq
end Erdos1020.Slice.SignWitness.Replay.Series
