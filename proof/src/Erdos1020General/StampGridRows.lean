import Erdos1020General.StampGridEnd
import Erdos1020General.StampReuse

/-! The low table identities before specialisation to one area. -/

namespace Erdos1020.Stamp.GridLow
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

theorem fromRow0 : RowsAt .grid .low pal 0 12 u0 :=
  RowsAt.of_check r0 (by decide +kernel)
theorem fromRow12 : RowsAt .grid .low pal 12 1 u12 :=
  RowsAt.of_check r12 (by decide +kernel)
theorem fromRow13 : RowsAt .grid .low pal 13 1 u13 :=
  RowsAt.of_check r13 (by decide +kernel)
theorem fromRow14 : RowsAt .grid .low pal 14 1 u14 :=
  RowsAt.of_check r14 (by decide +kernel)
theorem fromRow15 : RowsAt .grid .low pal 15 72 u15 :=
  RowsAt.of_check r15 (by decide +kernel)
theorem fromRow87 : RowsAt .grid .low pal 87 72 u87 :=
  RowsAt.of_check r87 (by decide +kernel)
theorem fromRow159 : RowsAt .grid .low pal 159 72 u159 :=
  RowsAt.of_check r159 (by decide +kernel)
theorem fromRow231 : RowsAt .grid .low pal 231 29 u231 :=
  RowsAt.of_check r231 (by decide +kernel)
theorem fromRow260 : RowsAt .grid .low pal 260 16 u260 :=
  RowsAt.of_check r260 (by decide +kernel)
theorem fromRow276 : RowsAt .grid .low pal 276 19 u276 :=
  RowsAt.of_check r276 (by decide +kernel)
theorem fromRow295 : RowsAt .grid .low pal 295 12 u295 :=
  RowsAt.of_check r295 (by decide +kernel)
theorem fromRow307 : RowsAt .grid .low pal 307 14 u307 :=
  RowsAt.of_check r307 (by decide +kernel)
theorem fromRow321 : RowsAt .grid .low pal 321 16 u321 :=
  RowsAt.of_check r321 (by decide +kernel)
theorem fromRow337 : RowsAt .grid .low pal 337 61 u337 :=
  RowsAt.of_check r337 (by decide +kernel)
theorem fromRow398 : RowsAt .grid .low pal 398 49 u398 :=
  RowsAt.of_check r398 (by decide +kernel)
theorem fromRow447 : RowsAt .grid .low pal 447 33 u447 :=
  RowsAt.of_check r447 (by decide +kernel)
theorem fromRow480 : RowsAt .grid .low pal 480 38 u480 :=
  RowsAt.of_check r480 (by decide +kernel)
theorem fromRow518 : RowsAt .grid .low pal 518 35 u518 :=
  RowsAt.of_check r518 (by decide +kernel)
theorem fromRow553 : RowsAt .grid .low pal 553 15 u553 :=
  RowsAt.of_check r553 (by decide +kernel)
theorem fromRow568 : RowsAt .grid .low pal 568 18 u568 :=
  RowsAt.of_check r568 (by decide +kernel)
theorem fromRow586 : RowsAt .grid .low pal 586 23 u586 :=
  RowsAt.of_check r586 (by decide +kernel)
theorem fromRow609 : RowsAt .grid .low pal 609 54 u609 :=
  RowsAt.of_check r609 (by decide +kernel)
theorem fromRow663 : RowsAt .grid .low pal 663 65 u663 :=
  RowsAt.of_check r663 (by decide +kernel)
theorem fromRow728 : RowsAt .grid .low pal 728 36 u728 :=
  RowsAt.of_check r728 (by decide +kernel)
theorem fromRow764 : RowsAt .grid .low pal 764 31 u764 :=
  RowsAt.of_check r764 (by decide +kernel)
theorem fromRow795 : RowsAt .grid .low pal 795 32 u795 :=
  RowsAt.of_check r795 (by decide +kernel)
theorem fromRow827 : RowsAt .grid .low pal 827 39 u827 :=
  RowsAt.of_check r827 (by decide +kernel)
theorem fromRow866 : RowsAt .grid .low pal 866 15 u866 :=
  RowsAt.of_check r866 (by decide +kernel)
theorem fromRow881 : RowsAt .grid .low pal 881 17 u881 :=
  RowsAt.of_check r881 (by decide +kernel)
theorem fromRow898 : RowsAt .grid .low pal 898 20 u898 :=
  RowsAt.of_check r898 (by decide +kernel)
theorem fromRow918 : RowsAt .grid .low pal 918 65 u918 :=
  RowsAt.of_check r918 (by decide +kernel)
theorem fromRow983 : RowsAt .grid .low pal 983 72 u983 :=
  RowsAt.of_check r983 (by decide +kernel)
theorem fromRow1055 : RowsAt .grid .low pal 1055 59 u1055 :=
  RowsAt.of_check r1055 (by decide +kernel)
theorem fromRow1114 : RowsAt .grid .low pal 1114 23 u1114 :=
  RowsAt.of_check r1114 (by decide +kernel)
theorem fromRow1137 : RowsAt .grid .low pal 1137 47 u1137 :=
  RowsAt.of_check r1137 (by decide +kernel)
theorem fromRow1184 : RowsAt .grid .low pal 1184 30 u1184 :=
  RowsAt.of_check r1184 (by decide +kernel)
theorem fromRow1214 : RowsAt .grid .low pal 1214 32 u1214 :=
  RowsAt.of_check r1214 (by decide +kernel)
theorem fromRow1246 : RowsAt .grid .low pal 1246 13 u1246 :=
  RowsAt.of_check r1246 (by decide +kernel)
theorem fromRow1259 : RowsAt .grid .low pal 1259 72 u1259 :=
  RowsAt.of_check r1259 (by decide +kernel)
theorem fromRow1331 : RowsAt .grid .low pal 1331 72 u1331 :=
  RowsAt.of_check r1331 (by decide +kernel)
theorem fromRow1403 : RowsAt .grid .low pal 1403 72 u1403 :=
  RowsAt.of_check r1403 (by decide +kernel)
theorem fromRow1475 : RowsAt .grid .low pal 1475 72 u1475 :=
  RowsAt.of_check r1475 (by decide +kernel)
theorem fromRow1547 : RowsAt .grid .low pal 1547 72 u1547 :=
  RowsAt.of_check r1547 (by decide +kernel)
theorem fromRow1619 : RowsAt .grid .low pal 1619 72 u1619 :=
  RowsAt.of_check r1619 (by decide +kernel)
theorem fromRow1691 : RowsAt .grid .low pal 1691 53 u1691 :=
  RowsAt.of_check r1691 (by decide +kernel)
theorem fromRow1744 : RowsAt .grid .low pal 1744 12 u1744 :=
  RowsAt.of_check r1744 (by decide +kernel)
theorem fromRow1756 : RowsAt .grid .low pal 1756 61 u1756 :=
  RowsAt.of_check r1756 (by decide +kernel)
theorem fromRow1817 : RowsAt .grid .low pal 1817 29 u1817 :=
  RowsAt.of_check r1817 (by decide +kernel)
theorem fromRow1846 : RowsAt .grid .low pal 1846 30 u1846 :=
  RowsAt.of_check r1846 (by decide +kernel)
theorem fromRow1876 : RowsAt .grid .low pal 1876 11 u1876 :=
  RowsAt.of_check r1876 (by decide +kernel)
theorem fromRow1887 : RowsAt .grid .low pal 1887 38 u1887 :=
  RowsAt.of_check r1887 (by decide +kernel)
theorem fromRow1925 : RowsAt .grid .low pal 1925 39 u1925 :=
  RowsAt.of_check r1925 (by decide +kernel)
theorem fromRow1964 : RowsAt .grid .low pal 1964 15 u1964 :=
  RowsAt.of_check r1964 (by decide +kernel)
theorem fromRow1979 : RowsAt .grid .low pal 1979 39 u1979 :=
  RowsAt.of_check r1979 (by decide +kernel)
theorem fromRow2018 : RowsAt .grid .low pal 2018 11 u2018 :=
  RowsAt.of_check r2018 (by decide +kernel)
theorem fromRow2029 : RowsAt .grid .low pal 2029 1 u2029 :=
  RowsAt.of_check r2029 (by decide +kernel)
theorem fromRow2030 : RowsAt .grid .low pal 2030 1 u2030 :=
  RowsAt.of_check r2030 (by decide +kernel)
theorem fromRow2031 : RowsAt .grid .low pal 2031 1 u2031 :=
  RowsAt.of_check r2031 (by decide +kernel)
theorem fromRow2032 : RowsAt .grid .low pal 2032 1 u2032 :=
  RowsAt.of_check r2032 (by decide +kernel)
theorem fromRow2033 : RowsAt .grid .low pal 2033 1 u2033 :=
  RowsAt.of_check r2033 (by decide +kernel)
theorem fromRow2034 : RowsAt .grid .low pal 2034 1 u2034 :=
  RowsAt.of_check r2034 (by decide +kernel)
theorem fromRow2035 : RowsAt .grid .low pal 2035 1 u2035 :=
  RowsAt.of_check r2035 (by decide +kernel)
theorem fromRow2036 : RowsAt .grid .low pal 2036 1 u2036 :=
  RowsAt.of_check r2036 (by decide +kernel)
theorem fromRow2037 : RowsAt .grid .low pal 2037 20 u2037 :=
  RowsAt.of_check r2037 (by decide +kernel)
theorem fromRow2057 : RowsAt .grid .low pal 2057 72 u2057 :=
  RowsAt.of_check r2057 (by decide +kernel)
theorem fromRow2129 : RowsAt .grid .low pal 2129 63 u2129 :=
  RowsAt.of_check r2129 (by decide +kernel)

def root : Pocket.Fast.Batch :=
  ((((((u0 ++ u12) ++ (u13 ++ u14)) ++ ((u15 ++ u87) ++ (u159 ++ u231))) ++ (((u260 ++ u276) ++ (u295 ++ u307)) ++ ((u321 ++ u337) ++ (u398 ++ u447)))) ++ ((((u480 ++ u518) ++ (u553 ++ u568)) ++ ((u586 ++ u609) ++ (u663 ++ u728))) ++ (((u764 ++ u795) ++ (u827 ++ u866)) ++ ((u881 ++ u898) ++ (u918 ++ (u983 ++ u1055)))))) ++ (((((u1114 ++ u1137) ++ (u1184 ++ u1214)) ++ ((u1246 ++ u1259) ++ (u1331 ++ u1403))) ++ (((u1475 ++ u1547) ++ (u1619 ++ u1691)) ++ ((u1744 ++ u1756) ++ (u1817 ++ u1846)))) ++ ((((u1876 ++ u1887) ++ (u1925 ++ u1964)) ++ ((u1979 ++ u2018) ++ (u2029 ++ u2030))) ++ (((u2031 ++ u2032) ++ (u2033 ++ u2034)) ++ ((u2035 ++ u2036) ++ (u2037 ++ (u2057 ++ u2129)))))))

theorem origin : RowsAt .grid .low pal 0 2192 root :=
  (RowsAt.join (RowsAt.join (RowsAt.join (RowsAt.join (RowsAt.join (RowsAt.join fromRow0 fromRow12 rfl) (RowsAt.join fromRow13 fromRow14 rfl) rfl) (RowsAt.join (RowsAt.join fromRow15 fromRow87 rfl) (RowsAt.join fromRow159 fromRow231 rfl) rfl) rfl) (RowsAt.join (RowsAt.join (RowsAt.join fromRow260 fromRow276 rfl) (RowsAt.join fromRow295 fromRow307 rfl) rfl) (RowsAt.join (RowsAt.join fromRow321 fromRow337 rfl) (RowsAt.join fromRow398 fromRow447 rfl) rfl) rfl) rfl) (RowsAt.join (RowsAt.join (RowsAt.join (RowsAt.join fromRow480 fromRow518 rfl) (RowsAt.join fromRow553 fromRow568 rfl) rfl) (RowsAt.join (RowsAt.join fromRow586 fromRow609 rfl) (RowsAt.join fromRow663 fromRow728 rfl) rfl) rfl) (RowsAt.join (RowsAt.join (RowsAt.join fromRow764 fromRow795 rfl) (RowsAt.join fromRow827 fromRow866 rfl) rfl) (RowsAt.join (RowsAt.join fromRow881 fromRow898 rfl) (RowsAt.join fromRow918 (RowsAt.join fromRow983 fromRow1055 rfl) rfl) rfl) rfl) rfl) rfl) (RowsAt.join (RowsAt.join (RowsAt.join (RowsAt.join (RowsAt.join fromRow1114 fromRow1137 rfl) (RowsAt.join fromRow1184 fromRow1214 rfl) rfl) (RowsAt.join (RowsAt.join fromRow1246 fromRow1259 rfl) (RowsAt.join fromRow1331 fromRow1403 rfl) rfl) rfl) (RowsAt.join (RowsAt.join (RowsAt.join fromRow1475 fromRow1547 rfl) (RowsAt.join fromRow1619 fromRow1691 rfl) rfl) (RowsAt.join (RowsAt.join fromRow1744 fromRow1756 rfl) (RowsAt.join fromRow1817 fromRow1846 rfl) rfl) rfl) rfl) (RowsAt.join (RowsAt.join (RowsAt.join (RowsAt.join fromRow1876 fromRow1887 rfl) (RowsAt.join fromRow1925 fromRow1964 rfl) rfl) (RowsAt.join (RowsAt.join fromRow1979 fromRow2018 rfl) (RowsAt.join fromRow2029 fromRow2030 rfl) rfl) rfl) (RowsAt.join (RowsAt.join (RowsAt.join fromRow2031 fromRow2032 rfl) (RowsAt.join fromRow2033 fromRow2034 rfl) rfl) (RowsAt.join (RowsAt.join fromRow2035 fromRow2036 rfl) (RowsAt.join fromRow2037 (RowsAt.join fromRow2057 fromRow2129 rfl) rfl) rfl) rfl) rfl) rfl) rfl)

#print axioms origin
end Erdos1020.Stamp.GridLow
