import Erdos1020General.CodeBase

/-! Check 19 consecutive groups of lower triangles at their original offsets. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def tracePiece0 : List (Term Entry) :=
  traceBlocks2280 ++ traceBlocks2304 ++ traceBlocks2328 ++ traceBlocks2352 ++ traceBlocks2376 ++ (traceBlocks2400.take 13)

theorem tracePiece0_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece0.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 0).take 23) := by code_refl

def tracePiece23 : List (Term Entry) :=
  (traceBlocks2400.drop 13) ++ traceBlocks2424 ++ traceBlocks2448 ++ traceBlocks2472 ++ traceBlocks2496 ++ traceBlocks2520 ++ (traceBlocks2544.take 2)

theorem tracePiece23_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece23.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 23).take 2) := by code_refl

def tracePiece25 : List (Term Entry) :=
  (traceBlocks2544.drop 2) ++ traceBlocks2568 ++ traceBlocks2592 ++ traceBlocks2616 ++ traceBlocks2640 ++ traceBlocks2664 ++ traceBlocks2688 ++ traceBlocks2712 ++ (traceBlocks2736.take 17)

theorem tracePiece25_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece25.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 25).take 2) := by code_refl

def tracePiece27 : List (Term Entry) :=
  (traceBlocks2736.drop 17) ++ traceBlocks2760 ++ traceBlocks2784 ++ traceBlocks2808 ++ traceBlocks2832 ++ traceBlocks2856 ++ traceBlocks2880 ++ traceBlocks2904 ++ traceBlocks2928 ++ (traceBlocks2952.take 11)

theorem tracePiece27_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece27.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 27).take 2) := by code_refl

def tracePiece29 : List (Term Entry) :=
  (traceBlocks2952.drop 11) ++ traceBlocks2976 ++ traceBlocks3000 ++ traceBlocks3024 ++ traceBlocks3048 ++ traceBlocks3072 ++ traceBlocks3096 ++ traceBlocks3120 ++ (traceBlocks3144.take 18)

theorem tracePiece29_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece29.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 29).take 2) := by code_refl

def tracePiece31 : List (Term Entry) :=
  (traceBlocks3144.drop 18) ++ traceBlocks3168 ++ traceBlocks3192 ++ traceBlocks3216 ++ traceBlocks3240 ++ traceBlocks3264 ++ (traceBlocks3288.take 15)

theorem tracePiece31_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece31.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 31).take 2) := by code_refl

def tracePiece33 : List (Term Entry) :=
  (traceBlocks3288.drop 15) ++ traceBlocks3312 ++ traceBlocks3336 ++ traceBlocks3360 ++ traceBlocks3384

theorem tracePiece33_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece33.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 33).take 1) := by code_refl

def tracePiece34 : List (Term Entry) :=
  traceBlocks3408 ++ traceBlocks3432 ++ traceBlocks3456 ++ traceBlocks3480 ++ traceBlocks3504 ++ traceBlocks3528 ++ traceBlocks3552 ++ (traceBlocks3576.take 3)

theorem tracePiece34_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece34.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 34).take 1) := by code_refl

def tracePiece35 : List (Term Entry) :=
  (traceBlocks3576.drop 3) ++ traceBlocks3600 ++ traceBlocks3624 ++ traceBlocks3648 ++ traceBlocks3672 ++ traceBlocks3696 ++ traceBlocks3720 ++ traceBlocks3744 ++ (traceBlocks3768.take 21)

theorem tracePiece35_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece35.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 35).take 2) := by code_refl

def tracePiece37 : List (Term Entry) :=
  (traceBlocks3768.drop 21) ++ traceBlocks3792 ++ traceBlocks3816 ++ traceBlocks3840 ++ traceBlocks3864 ++ traceBlocks3888 ++ traceBlocks3912 ++ traceBlocks3936 ++ traceBlocks3960 ++ (traceBlocks3984.take 4)

theorem tracePiece37_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece37.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 37).take 2) := by code_refl

def tracePiece39 : List (Term Entry) :=
  (traceBlocks3984.drop 4) ++ traceBlocks4008 ++ traceBlocks4032 ++ traceBlocks4056 ++ traceBlocks4080 ++ traceBlocks4104 ++ (traceBlocks4128.take 1)

theorem tracePiece39_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece39.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 39).take 2) := by code_refl

def tracePiece41 : List (Term Entry) :=
  (traceBlocks4128.drop 1) ++ traceBlocks4152 ++ traceBlocks4176 ++ traceBlocks4200 ++ (traceBlocks4224.take 10)

theorem tracePiece41_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece41.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 41).take 1) := by code_refl

def tracePiece42 : List (Term Entry) :=
  (traceBlocks4224.drop 10) ++ traceBlocks4248 ++ traceBlocks4272 ++ traceBlocks4296 ++ traceBlocks4320 ++ traceBlocks4344 ++ traceBlocks4368 ++ (traceBlocks4392.take 13)

theorem tracePiece42_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece42.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 42).take 1) := by code_refl

def tracePiece43 : List (Term Entry) :=
  (traceBlocks4392.drop 13) ++ traceBlocks4416 ++ traceBlocks4440 ++ traceBlocks4464 ++ (traceBlocks4488.take 22)

theorem tracePiece43_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece43.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 43).take 1) := by code_refl

def tracePiece44 : List (Term Entry) :=
  (traceBlocks4488.drop 22) ++ traceBlocks4512 ++ traceBlocks4536 ++ traceBlocks4560 ++ traceBlocks4584 ++ traceBlocks4608 ++ traceBlocks4632 ++ (traceBlocks4656.take 7)

theorem tracePiece44_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece44.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 44).take 1) := by code_refl

def tracePiece45 : List (Term Entry) :=
  (traceBlocks4656.drop 7) ++ traceBlocks4680 ++ traceBlocks4704 ++ traceBlocks4728 ++ traceBlocks4752 ++ traceBlocks4776 ++ traceBlocks4800 ++ traceBlocks4824 ++ traceBlocks4848 ++ (traceBlocks4872.take 8)

theorem tracePiece45_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece45.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 45).take 5) := by code_refl

def tracePiece50 : List (Term Entry) :=
  (traceBlocks4872.drop 8) ++ traceBlocks4896 ++ traceBlocks4920 ++ traceBlocks4944 ++ traceBlocks4968 ++ traceBlocks4992 ++ traceBlocks5016 ++ traceBlocks5040 ++ traceBlocks5064 ++ (traceBlocks5088.take 16)

theorem tracePiece50_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece50.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 50).take 8) := by code_refl

def tracePiece58 : List (Term Entry) :=
  (traceBlocks5088.drop 16) ++ traceBlocks5112 ++ traceBlocks5136 ++ traceBlocks5160 ++ traceBlocks5184 ++ traceBlocks5208 ++ traceBlocks5232 ++ traceBlocks5256 ++ traceBlocks5280 ++ (traceBlocks5304.take 10)

theorem tracePiece58_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece58.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 58).take 8) := by code_refl

def tracePiece66 : List (Term Entry) :=
  (traceBlocks5304.drop 10) ++ traceBlocks5328 ++ traceBlocks5352 ++ traceBlocks5376 ++ (traceBlocks5400.take 19)

theorem tracePiece66_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    tracePiece66.map (readEntry z v) = package ((((v.splice.markedPanel z).blocks).drop 66).take 5) := by code_refl

def traceData : List (Term Entry) :=
  tracePiece0 ++ tracePiece23 ++ tracePiece25 ++ tracePiece27 ++ tracePiece29 ++ tracePiece31 ++ tracePiece33 ++ tracePiece34 ++ tracePiece35 ++ tracePiece37 ++ tracePiece39 ++ tracePiece41 ++ tracePiece42 ++ tracePiece43 ++ tracePiece44 ++ tracePiece45 ++ tracePiece50 ++ tracePiece58 ++ tracePiece66

theorem traceData_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    traceData.map (readEntry z v) = package ((v.splice.markedPanel z).blocks) := by
  have eq : (v.splice.markedPanel z).blocks =
      ((((v.splice.markedPanel z).blocks).drop 0).take 23) ++
      ((((v.splice.markedPanel z).blocks).drop 23).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 25).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 27).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 29).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 31).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 33).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 34).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 35).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 37).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 39).take 2) ++
      ((((v.splice.markedPanel z).blocks).drop 41).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 42).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 43).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 44).take 1) ++
      ((((v.splice.markedPanel z).blocks).drop 45).take 5) ++
      ((((v.splice.markedPanel z).blocks).drop 50).take 8) ++
      ((((v.splice.markedPanel z).blocks).drop 58).take 8) ++
      ((((v.splice.markedPanel z).blocks).drop 66).take 5) := by code_refl
  rw [eq]
  simp only [traceData,List.map_append,pack_append,tracePiece0_checked ,tracePiece23_checked ,tracePiece25_checked ,tracePiece27_checked ,tracePiece29_checked ,tracePiece31_checked ,tracePiece33_checked ,tracePiece34_checked ,tracePiece35_checked ,tracePiece37_checked ,tracePiece39_checked ,tracePiece41_checked ,tracePiece42_checked ,tracePiece43_checked ,tracePiece44_checked ,tracePiece45_checked ,tracePiece50_checked ,tracePiece58_checked ,tracePiece66_checked]

#print axioms traceData_checked
end Erdos1020.Slice.Traces.Moments.Code
