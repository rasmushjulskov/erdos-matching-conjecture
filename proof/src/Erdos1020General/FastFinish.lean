import Erdos1020General.FastGroup00
import Erdos1020General.FastGroup01
import Erdos1020General.FastGroup02
import Erdos1020General.FastGroup03
import Erdos1020General.FastGroup04
import Erdos1020General.FastGroup05
import Erdos1020General.FastGroup06
import Erdos1020General.FastGroup07
import Erdos1020General.FastGroup08
import Erdos1020General.FastGroup09
import Erdos1020General.FastGroup10
import Erdos1020General.FastGroup11
import Erdos1020General.FastGroup12
import Erdos1020General.FastGroup13
import Erdos1020General.FastGroup14
import Erdos1020General.FastGroup15
import Erdos1020General.FastGroup16
import Erdos1020General.FastGroup17
import Erdos1020General.FastGroup18
import Erdos1020General.FastGroup19
import Erdos1020General.FastGroup20
import Erdos1020General.FastGroup21
import Erdos1020General.FastGroup22
import Erdos1020General.FastGroup23
import Erdos1020General.FastGroup24
import Erdos1020General.FastGroup25
import Erdos1020General.FastGroup26
import Erdos1020General.FastGroup27
import Erdos1020General.FastGroup28
import Erdos1020General.FastGroup29
import Erdos1020General.FastGroup30
import Erdos1020General.FastGroup31
import Erdos1020General.FastGroup32
import Erdos1020General.FastGroup33
import Erdos1020General.FastGroup34
import Erdos1020General.FastGroup35
import Erdos1020General.FastGroup36
import Erdos1020General.FastGroup37
import Erdos1020General.FastGroup38
import Erdos1020General.FastGroup39
import Erdos1020General.FastGroup40
import Erdos1020General.FastGroup41
import Erdos1020General.FastGroup42
import Erdos1020General.FastGroup43
import Erdos1020General.FastGroup44
import Erdos1020General.FastGroup45
import Erdos1020General.FastGroup46
import Erdos1020General.FastGroup47
import Erdos1020General.FastGroup48
import Erdos1020General.FastGroup49
import Erdos1020General.FastGroup50
import Erdos1020General.FastGroup51
import Erdos1020General.FastGroup52
import Erdos1020General.FastGroup53
import Erdos1020General.FastGroup54
import Erdos1020General.FastGroup55

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

theorem allCells : Accounts 4 3 .low data.D (copy data.a) 0 2192 9625 :=
  (Accounts.join (Accounts.join (Accounts.join (Accounts.join (Accounts.join group0 (Accounts.join group1 group2 rfl) rfl) (Accounts.join (Accounts.join group3 group4 rfl) (Accounts.join group5 group6 rfl) rfl) rfl) (Accounts.join (Accounts.join group7 (Accounts.join group8 group9 rfl) rfl) (Accounts.join (Accounts.join group10 group11 rfl) (Accounts.join group12 group13 rfl) rfl) rfl) rfl) (Accounts.join (Accounts.join (Accounts.join group14 (Accounts.join group15 group16 rfl) rfl) (Accounts.join (Accounts.join group17 group18 rfl) (Accounts.join group19 group20 rfl) rfl) rfl) (Accounts.join (Accounts.join group21 (Accounts.join group22 group23 rfl) rfl) (Accounts.join (Accounts.join group24 group25 rfl) (Accounts.join group26 group27 rfl) rfl) rfl) rfl) rfl) (Accounts.join (Accounts.join (Accounts.join (Accounts.join group28 (Accounts.join group29 group30 rfl) rfl) (Accounts.join (Accounts.join group31 group32 rfl) (Accounts.join group33 group34 rfl) rfl) rfl) (Accounts.join (Accounts.join group35 (Accounts.join group36 group37 rfl) rfl) (Accounts.join (Accounts.join group38 group39 rfl) (Accounts.join group40 group41 rfl) rfl) rfl) rfl) (Accounts.join (Accounts.join (Accounts.join group42 (Accounts.join group43 group44 rfl) rfl) (Accounts.join (Accounts.join group45 group46 rfl) (Accounts.join group47 group48 rfl) rfl) rfl) (Accounts.join (Accounts.join group49 (Accounts.join group50 group51 rfl) rfl) (Accounts.join (Accounts.join group52 group53 rfl) (Accounts.join group54 group55 rfl) rfl) rfl) rfl) rfl) rfl)

theorem count : 9625 = (unpack (copy data.a)).length := by decide +kernel
theorem wide : (copy data.a).length = Erdos1020.Slice.Traces.Moments.width .low := by decide +kernel

open Erdos1020.Slice.Traces.Moments
theorem aligned : ArithmeticAgreement 4 3 .low (data.array 4 .low) := by
  rw [← copy_at]
  exact allCells.agreement (by decide) (by decide) (by decide +kernel) count wide

theorem excluded : Numeric .low 5 3 := numeric aligned

#print axioms count
#print axioms wide
#print axioms allCells
#print axioms aligned
#print axioms excluded
end Erdos1020.Pocket.Fast.K5
