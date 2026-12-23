import Erdos1020General.StampMedProof300
import Erdos1020General.StampMedProof301
import Erdos1020General.StampMedProof302
import Erdos1020General.StampMedProof303
import Erdos1020General.StampMedProof304
import Erdos1020General.StampMedProof305
import Erdos1020General.StampMedProof306
import Erdos1020General.StampMedProof307
import Erdos1020General.StampMedProof308
import Erdos1020General.StampMedProof309
import Erdos1020General.StampMedProof310
import Erdos1020General.StampMedProof311
import Erdos1020General.StampMedProof312
import Erdos1020General.StampMedProof313
import Erdos1020General.StampMedProof314
import Erdos1020General.StampMedProof315
import Erdos1020General.StampMedProof316

/-! Generated row data for the medium region in the two-parameter corner. -/
namespace Erdos1020.Stamp.CornerMedium
open Erdos1020.Domains Symbolic Print
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
set_option synthInstance.maxSize 512

def section3 : Pocket.Fast.Batch :=
  ((((block300 ++ block301) ++ (block302 ++ block303)) ++ ((block304 ++ block305) ++ (block306 ++ block307))) ++ (((block308 ++ block309) ++ (block310 ++ block311)) ++ ((block312 ++ block313) ++ (block314 ++ (block315 ++ block316)))))

theorem part3 : Interval .corner .medium pal s 2392 3157 10288 section3 :=
  (Interval.join (Interval.join (Interval.join (Interval.join proof300 proof301 rfl) (Interval.join proof302 proof303 rfl) rfl) (Interval.join (Interval.join proof304 proof305 rfl) (Interval.join proof306 proof307 rfl) rfl) rfl) (Interval.join (Interval.join (Interval.join proof308 proof309 rfl) (Interval.join proof310 proof311 rfl) rfl) (Interval.join (Interval.join proof312 proof313 rfl) (Interval.join proof314 (Interval.join proof315 proof316 rfl) rfl) rfl) rfl) rfl)

#print axioms part3
end Erdos1020.Stamp.CornerMedium
