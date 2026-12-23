import Erdos1020General.PocketAt73First

/-! Independent evaluation of thirteen sparse rows in the far region. -/

namespace Erdos1020.Pocket.At73

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def v152 : Vector := [
  (0,-12145419/1124260900), (1,21780213/57360250), (2,-785213/1077750),
  (4,-34470487/1124260900), (3,23307953/562130450), (5,2057/5250),
  (6,32604/83825), (7,-1482/2395), (8,-484/1225)]

theorem row152 : read 6 3 .far (cols 6) 152 = some v152 := by decide +kernel

def v153 : Vector := [
  (0,-208197/6424348), (2,499681/862200), (4,208197/3212174),
  (3,-208197/6424348), (5,-187/300), (6,-1482/2395),
  (8,22/35)]

theorem row153 : read 6 3 .far (cols 6) 153 = some v153 := by decide +kernel

def v154 : Vector := [
  (0,17017/13766460), (4,4301/5506584), (3,-18513/9177640),
  (5,119/120), (8,-1)]

theorem row154 : read 6 3 .far (cols 6) 154 = some v154 := by decide +kernel

def v1983 : Vector := [
  (0,7667/828191), (4,-3196391/3312764), (3,166617/174356),
  (6,1), (8,-479/1092)]

theorem row1983 : read 6 3 .far (cols 6) 1983 = some v1983 := by decide +kernel

def v2156 : Vector := [
  (0,-131/285), (4,1)]

theorem row2156 : read 6 3 .far (cols 6) 2156 = some v2156 := by decide +kernel

def v2168 : Vector := [
  (0,-7991/28500), (4,6097/5700), (3,-1)]

theorem row2168 : read 6 3 .far (cols 6) 2168 = some v2168 := by decide +kernel

#print axioms row152
#print axioms row153
#print axioms row154
#print axioms row1983
#print axioms row2156
#print axioms row2168

end Erdos1020.Pocket.At73
