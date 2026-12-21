import Erdos1020General.CodeChunks

/-! Check 12 consecutive groups of lower triangles at their original offsets. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def basePiece0 : List (Term Entry) :=
  baseBlocks16 ++ baseBlocks40 ++ baseBlocks64 ++ baseBlocks88 ++ baseBlocks112 ++ baseBlocks136 ++ baseBlocks160 ++ (baseBlocks184.take 10)

theorem basePiece0_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece0.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 0).take 8) := by code_refl

def basePiece8 : List (Term Entry) :=
  (baseBlocks184.drop 10) ++ baseBlocks208 ++ baseBlocks232 ++ baseBlocks256 ++ baseBlocks280 ++ baseBlocks304 ++ baseBlocks328 ++ baseBlocks352 ++ baseBlocks376 ++ (baseBlocks400.take 4)

theorem basePiece8_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece8.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 8).take 1) := by code_refl

def basePiece9 : List (Term Entry) :=
  (baseBlocks400.drop 4) ++ baseBlocks424 ++ baseBlocks448 ++ baseBlocks472 ++ (baseBlocks496.take 13)

theorem basePiece9_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece9.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 9).take 1) := by code_refl

def basePiece10 : List (Term Entry) :=
  (baseBlocks496.drop 13) ++ baseBlocks520 ++ baseBlocks544 ++ baseBlocks568 ++ baseBlocks592 ++ baseBlocks616 ++ baseBlocks640 ++ baseBlocks664 ++ baseBlocks688 ++ (baseBlocks712.take 7)

theorem basePiece10_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece10.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 10).take 1) := by code_refl

def basePiece11 : List (Term Entry) :=
  (baseBlocks712.drop 7) ++ baseBlocks736 ++ baseBlocks760 ++ baseBlocks784 ++ (baseBlocks808.take 16)

theorem basePiece11_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece11.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 11).take 1) := by code_refl

def basePiece12 : List (Term Entry) :=
  (baseBlocks808.drop 16) ++ baseBlocks832 ++ baseBlocks856 ++ baseBlocks880 ++ baseBlocks904 ++ baseBlocks928 ++ baseBlocks952 ++ baseBlocks976 ++ baseBlocks1000 ++ (baseBlocks1024.take 10)

theorem basePiece12_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece12.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 12).take 1) := by code_refl

def basePiece13 : List (Term Entry) :=
  (baseBlocks1024.drop 10) ++ baseBlocks1048 ++ baseBlocks1072 ++ baseBlocks1096 ++ (baseBlocks1120.take 19)

theorem basePiece13_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece13.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 13).take 1) := by code_refl

def basePiece14 : List (Term Entry) :=
  (baseBlocks1120.drop 19) ++ baseBlocks1144 ++ baseBlocks1168 ++ baseBlocks1192 ++ baseBlocks1216 ++ baseBlocks1240 ++ baseBlocks1264 ++ baseBlocks1288 ++ baseBlocks1312 ++ (baseBlocks1336.take 13)

theorem basePiece14_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece14.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 14).take 1) := by code_refl

def basePiece15 : List (Term Entry) :=
  (baseBlocks1336.drop 13) ++ baseBlocks1360 ++ baseBlocks1384 ++ baseBlocks1408 ++ (baseBlocks1432.take 22)

theorem basePiece15_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece15.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 15).take 1) := by code_refl

def basePiece16 : List (Term Entry) :=
  (baseBlocks1432.drop 22) ++ baseBlocks1456 ++ baseBlocks1480 ++ baseBlocks1504 ++ baseBlocks1528 ++ baseBlocks1552 ++ baseBlocks1576 ++ baseBlocks1600 ++ baseBlocks1624 ++ (baseBlocks1648.take 16)

theorem basePiece16_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece16.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 16).take 1) := by code_refl

def basePiece17 : List (Term Entry) :=
  (baseBlocks1648.drop 16) ++ baseBlocks1672 ++ baseBlocks1696 ++ baseBlocks1720 ++ baseBlocks1744 ++ baseBlocks1768 ++ baseBlocks1792 ++ baseBlocks1816 ++ baseBlocks1840 ++ (baseBlocks1864.take 10)

theorem basePiece17_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece17.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 17).take 6) := by code_refl

def basePiece23 : List (Term Entry) :=
  (baseBlocks1864.drop 10) ++ baseBlocks1888 ++ baseBlocks1912 ++ baseBlocks1936 ++ baseBlocks1960 ++ baseBlocks1984 ++ baseBlocks2008 ++ baseBlocks2032 ++ (baseBlocks2056.take 6)

theorem basePiece23_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    basePiece23.map (readEntry z v) = package ((((v.splice.core z).blocks).drop 23).take 18) := by code_refl

def baseData : List (Term Entry) :=
  basePiece0 ++ basePiece8 ++ basePiece9 ++ basePiece10 ++ basePiece11 ++ basePiece12 ++ basePiece13 ++ basePiece14 ++ basePiece15 ++ basePiece16 ++ basePiece17 ++ basePiece23

theorem baseData_checked {n m r : ℕ} (z : Region) (v : Book n m r) :
    baseData.map (readEntry z v) = package ((v.splice.core z).blocks) := by
  have eq : (v.splice.core z).blocks =
      ((((v.splice.core z).blocks).drop 0).take 8) ++
      ((((v.splice.core z).blocks).drop 8).take 1) ++
      ((((v.splice.core z).blocks).drop 9).take 1) ++
      ((((v.splice.core z).blocks).drop 10).take 1) ++
      ((((v.splice.core z).blocks).drop 11).take 1) ++
      ((((v.splice.core z).blocks).drop 12).take 1) ++
      ((((v.splice.core z).blocks).drop 13).take 1) ++
      ((((v.splice.core z).blocks).drop 14).take 1) ++
      ((((v.splice.core z).blocks).drop 15).take 1) ++
      ((((v.splice.core z).blocks).drop 16).take 1) ++
      ((((v.splice.core z).blocks).drop 17).take 6) ++
      ((((v.splice.core z).blocks).drop 23).take 18) := by code_refl
  rw [eq]
  simp only [baseData,List.map_append,pack_append,basePiece0_checked ,basePiece8_checked ,basePiece9_checked ,basePiece10_checked ,basePiece11_checked ,basePiece12_checked ,basePiece13_checked ,basePiece14_checked ,basePiece15_checked ,basePiece16_checked ,basePiece17_checked ,basePiece23_checked]

#print axioms baseData_checked
end Erdos1020.Slice.Traces.Moments.Code
