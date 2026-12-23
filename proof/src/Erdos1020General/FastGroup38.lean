import Erdos1020General.FastPiece
import Erdos1020General.FastLink

/-! Fixed low point at k = 5, r = 3. Generated from the row and column addresses. -/
namespace Erdos1020.Pocket.Fast.K5
open Erdos1020.Slice.SignWitness.K5R3Low
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def part1181 : Batch := [
  [(74,27,501170796482543276871600000), (60,54,1605398760161113903385400000), (55,34,969297364625578205817600000), (56,64,-285596544934322149928400000), (462,7,-362487922416639651832200000)]]

theorem piece1181 : Accounts 4 3 .low data.D (copy data.a) 1181 1 5 := by
  apply Accounts.of_piece (l := part1181)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1182 : Batch := [
  [(81,30,4176423304021193973930000000), (79,27,1120750077848324800476600000), (63,29,2423243411563945514544000000), (86,42,-626115502356013944073800000), (525,4,-362487922416639651832200000)]]

theorem piece1182 : Accounts 4 3 .low data.D (copy data.a) 1182 1 5 := by
  apply Accounts.of_piece (l := part1182)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1183 : Batch := [
  [(84,24,10023415929650865537432000000), (93,8,11693985251259343127004000000), (89,10,-2392952868919396195612200000), (96,4,484648682312789102908800000), (69,13,908716279336479567954000000), (91,36,-417410334904009296049200000), (545,1,-362487922416639651832200000)]]

theorem piece1183 : Accounts 4 3 .low data.D (copy data.a) 1183 1 7 := by
  apply Accounts.of_piece (l := part1183)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1184 : Batch := [
  [(84,25,2672910914573564143315200000), (93,9,3341138643216955179144000000), (89,11,545229767601887740772400000), (96,5,1696270388094761860180800000), (69,14,1211621705781972757272000000), (91,37,-626115502356013944073800000), (546,2,-362487922416639651832200000)]]

theorem piece1184 : Accounts 4 3 .low data.D (copy data.a) 1184 1 7 := by
  apply Accounts.of_piece (l := part1184)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1185 : Batch := [
  [(13,73,362487922416639651832200000), (125,14,-362487922416639651832200000)],
  [(52,58,333195969090042508249800000), (26,84,241658614944426434554800000), (162,12,-362487922416639651832200000)]]

theorem piece1185 : Accounts 4 3 .low data.D (copy data.a) 1185 2 5 := by
  apply Accounts.of_piece (l := part1185)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1187 : Batch := [
  [(53,68,1181331163137423438340200000), (54,58,32953447492421786530200000), (461,8,-362487922416639651832200000)]]

theorem piece1187 : Accounts 4 3 .low data.D (copy data.a) 1187 1 3 := by
  apply Accounts.of_piece (l := part1187)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1188 : Batch := [
  [(74,28,501170796482543276871600000), (60,55,1605398760161113903385400000), (55,35,969297364625578205817600000), (56,65,-285596544934322149928400000), (462,8,-362487922416639651832200000)]]

theorem piece1188 : Accounts 4 3 .low data.D (copy data.a) 1188 1 5 := by
  apply Accounts.of_piece (l := part1188)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1189 : Batch := [
  [(81,31,4176423304021193973930000000), (79,28,1120750077848324800476600000), (63,30,2423243411563945514544000000), (86,43,-626115502356013944073800000), (525,5,-362487922416639651832200000)]]

theorem piece1189 : Accounts 4 3 .low data.D (copy data.a) 1189 1 5 := by
  apply Accounts.of_piece (l := part1189)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1190 : Batch := [
  [(81,32,1169398525125934312700400000), (79,29,1029878449914676843681200000), (63,31,1696270388094761860180800000), (86,44,-285596544934322149928400000), (547,2,-362487922416639651832200000)]]

theorem piece1190 : Accounts 4 3 .low data.D (copy data.a) 1190 1 5 := by
  apply Accounts.of_piece (l := part1190)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1191 : Batch := [
  [(74,29,167056932160847758957200000), (60,56,848135194047380930090400000), (55,36,605810852890986378636000000), (56,66,32953447492421786530200000), (463,5,-362487922416639651832200000)]]

theorem piece1191 : Accounts 4 3 .low data.D (copy data.a) 1191 1 5 := by
  apply Accounts.of_piece (l := part1191)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1192 : Batch := [
  [(26,85,362487922416639651832200000), (126,11,-362487922416639651832200000)],
  [(53,69,333195969090042508249800000), (54,59,241658614944426434554800000), (164,7,-362487922416639651832200000)]]

theorem piece1192 : Accounts 4 3 .low data.D (copy data.a) 1192 2 5 := by
  apply Accounts.of_piece (l := part1192)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1194 : Batch := [
  [(60,57,908716279336479567954000000), (55,37,272614883800943870386200000), (56,67,32953447492421786530200000), (465,4,-362487922416639651832200000)]]

theorem piece1194 : Accounts 4 3 .low data.D (copy data.a) 1194 1 4 := by
  apply Accounts.of_piece (l := part1194)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1195 : Batch := [
  [(81,33,501170796482543276871600000), (79,30,1453946046938367308726400000), (63,32,1120750077848324800476600000), (86,45,-285596544934322149928400000), (526,4,-362487922416639651832200000)]]

theorem piece1195 : Accounts 4 3 .low data.D (copy data.a) 1195 1 5 := by
  apply Accounts.of_piece (l := part1195)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1196 : Batch := [
  [(84,26,2505853982412716384358000000), (93,10,1670569321608477589572000000), (89,12,1211621705781972757272000000), (96,6,1726560930739311179112600000), (69,15,605810852890986378636000000), (91,38,-626115502356013944073800000), (548,1,-362487922416639651832200000)]]

theorem piece1196 : Accounts 4 3 .low data.D (copy data.a) 1196 1 7 := by
  apply Accounts.of_piece (l := part1196)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1197 : Batch := [
  [(84,27,501170796482543276871600000), (93,11,668227728643391035828800000), (89,13,878425736691930249022200000), (96,7,1120750077848324800476600000), (69,16,726973023469183654363200000), (91,39,-285596544934322149928400000), (549,1,-362487922416639651832200000)]]

theorem piece1197 : Accounts 4 3 .low data.D (copy data.a) 1197 1 7 := by
  apply Accounts.of_piece (l := part1197)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def part1198 : Batch := [
  [(81,34,167056932160847758957200000), (79,31,575520310246437059704200000), (63,33,878425736691930249022200000), (86,46,32953447492421786530200000), (550,2,-362487922416639651832200000)]]

theorem piece1198 : Accounts 4 3 .low data.D (copy data.a) 1198 1 5 := by
  apply Accounts.of_piece (l := part1198)
  · unfold delivers
    apply beq_iff_eq.mp
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem group38 : Accounts 4 3 .low data.D (copy data.a) 1181 18 85 :=
  (Accounts.join (Accounts.join (Accounts.join (Accounts.join piece1181 piece1182 rfl) (Accounts.join piece1183 piece1184 rfl) rfl) (Accounts.join (Accounts.join piece1185 piece1187 rfl) (Accounts.join piece1188 piece1189 rfl) rfl) rfl) (Accounts.join (Accounts.join (Accounts.join piece1190 piece1191 rfl) (Accounts.join piece1192 piece1194 rfl) rfl) (Accounts.join (Accounts.join piece1195 piece1196 rfl) (Accounts.join piece1197 piece1198 rfl) rfl) rfl) rfl)

#print axioms group38
end Erdos1020.Pocket.Fast.K5
