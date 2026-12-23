import Erdos1020General.FastStage

/-! Exact intermediate values of the upper eighth moment at k = 5, r = 3. -/
namespace Erdos1020.Pocket.Fast.K5
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192

def value0_51 : Maybe := some [([4, 4, 26],16562/1331), ([4, 13, 13],331240/35937), ([4, 56],3913/1089), ([13, 54],2821/363), ([26, 26],3185/1089), ([91],-3)]

theorem step0_51 : readStage (stageBlock 4 3 .low 51) 0 = value0_51 := by
  apply beq_iff_eq.mp
  decide +kernel

def value0_48 : Maybe := some [([4, 4, 26],778414/35937), ([4, 13, 13],761852/35937), ([4, 56],-2366/1089), ([13, 54],6916/1089), ([26, 26],4732/1089), ([91],-29/11)]

theorem step0_48 : readStage (stageBlock 4 3 .low 48) 0 = value0_48 := by
  rw [substitute 48 3 step0_51]
  apply beq_iff_eq.mp
  decide +kernel

def value0_44 : Maybe := some [([4, 4, 26],331240/11979), ([4, 13, 13],1159340/35937), ([4, 56],-7189/1089), ([13, 54],1456/1089), ([26, 26],910/363), ([91],-38/33)]

theorem step0_44 : readStage (stageBlock 4 3 .low 44) 0 = value0_44 := by
  rw [substitute 44 4 step0_48]
  apply beq_iff_eq.mp
  decide +kernel

def value0_39 : Maybe := some [([4, 4, 26],1523704/35937), ([4, 13, 13],1755572/35937), ([4, 56],-13195/1089), ([13, 54],3185/1089), ([26, 26],5642/1089), ([91],-68/33)]

theorem step0_39 : readStage (stageBlock 4 3 .low 39) 0 = value0_39 := by
  rw [substitute 39 5 step0_44]
  apply beq_iff_eq.mp
  decide +kernel

def value0_34 : Maybe := some [([4, 4, 26],1871506/35937), ([4, 13, 13],2351804/35937), ([4, 56],-1729/99), ([13, 54],1456/1089), ([26, 26],7280/1089), ([91],-64/33)]

theorem step0_34 : readStage (stageBlock 4 3 .low 34) 0 = value0_34 := by
  rw [substitute 34 5 step0_39]
  apply beq_iff_eq.mp
  decide +kernel

def value0_30 : Maybe := some [([4, 4, 26],2318680/35937), ([4, 13, 13],2898350/35937), ([4, 56],-25298/1089), ([13, 54],-182/99), ([26, 26],6370/1089), ([91],-13/11)]

theorem step0_30 : readStage (stageBlock 4 3 .low 30) 0 = value0_30 := by
  rw [substitute 30 4 step0_34]
  apply beq_iff_eq.mp
  decide +kernel

def value0_26 : Maybe := some [([4, 4, 26],2567110/35937), ([4, 13, 13],3196466/35937), ([4, 56],-30667/1089), ([13, 54],-2548/363), ([26, 26],1183/363), ([91],7/11)]

theorem step0_26 : readStage (stageBlock 4 3 .low 26) 0 = value0_26 := by
  rw [substitute 26 4 step0_30]
  apply beq_iff_eq.mp
  decide +kernel

def value0_21 : Maybe := some [([4, 4, 26],977158/11979), ([4, 13, 13],3842384/35937), ([4, 56],-12922/363), ([13, 54],-17108/1089), ([26, 26],-91/363), ([91],36/11)]

theorem step0_21 : readStage (stageBlock 4 3 .low 21) 0 = value0_21 := by
  rw [substitute 21 5 step0_26]
  apply beq_iff_eq.mp
  decide +kernel

def value0_16 : Maybe := some [([4, 4, 26],3262714/35937), ([4, 13, 13],4339244/35937), ([4, 56],-15379/363), ([13, 54],-25298/1089), ([26, 26],-3913/1089), ([91],63/11)]

theorem step0_16 : readStage (stageBlock 4 3 .low 16) 0 = value0_16 := by
  rw [substitute 16 5 step0_21]
  apply beq_iff_eq.mp
  decide +kernel

def value0_12 : Maybe := some [([4, 4, 26],1159340/11979), ([4, 13, 13],4637360/35937), ([4, 56],-50960/1089), ([13, 54],-10192/363), ([26, 26],-6370/1089), ([91],81/11)]

theorem step0_12 : readStage (stageBlock 4 3 .low 12) 0 = value0_12 := by
  rw [substitute 12 4 step0_16]
  apply beq_iff_eq.mp
  decide +kernel

def value0_8 : Maybe := some [([4, 4, 26],1159340/11979), ([4, 13, 13],4637360/35937), ([4, 56],-50960/1089), ([13, 54],-10192/363), ([26, 26],-6370/1089), ([91],81/11)]

theorem step0_8 : readStage (stageBlock 4 3 .low 8) 0 = value0_8 := by
  rw [substitute 8 4 step0_12]
  apply beq_iff_eq.mp
  decide +kernel

def value0_4 : Maybe := some [([4, 4, 26],1159340/11979), ([4, 13, 13],4637360/35937), ([4, 56],-50960/1089), ([13, 54],-10192/363), ([26, 26],-6370/1089), ([91],81/11)]

theorem step0_4 : readStage (stageBlock 4 3 .low 4) 0 = value0_4 := by
  rw [substitute 4 4 step0_8]
  apply beq_iff_eq.mp
  decide +kernel

def value0_2 : Maybe := some [([4, 4, 26],1159340/11979), ([4, 13, 13],4637360/35937), ([4, 56],-50960/1089), ([13, 54],-10192/363), ([26, 26],-6370/1089), ([91],81/11)]

theorem step0_2 : readStage (stageBlock 4 3 .low 2) 0 = value0_2 := by
  rw [substitute 2 2 step0_4]
  apply beq_iff_eq.mp
  decide +kernel

def value0_0 : Maybe := some [([4, 4, 26],1159340/11979), ([4, 13, 13],4637360/35937), ([4, 56],-50960/1089), ([13, 54],-10192/363), ([26, 26],-6370/1089), ([91],81/11), ([533],-1)]

theorem step0_0 : readStage (stageBlock 4 3 .low 0) 0 = value0_0 := by
  rw [substitute 0 2 step0_2]
  apply beq_iff_eq.mp
  decide +kernel

#print axioms step0_0
end Erdos1020.Pocket.Fast.K5
