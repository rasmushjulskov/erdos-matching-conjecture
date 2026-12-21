import Erdos1020General.CodeLookup14

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red19659 : Term Key := (.mul .one (.sub red2715 (.mul .one red2727)))
def entry1100 : Entry := ⟨(.moment .v (.raw [1,3])),red19659,fun _ _ => by code_refl⟩
def red19672 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k44))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k44))) (.arg (.name .m)))) (.add red2453 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k32))) (.mul .one (.atom Dict.k44))) (.arg (.name .m)))) red2463))))
def red19674 : Term Key := (.mul .one (.sub red10918 red19672))
def entry1101 : Entry := ⟨(.moment .v (.raw [1,4])),red19674,fun _ _ => by code_refl⟩
def entry1102 : Entry := ⟨(.moment .v (.raw [1])),(.mul .one (.sub (.mul .one red2538) (.mul .one red2527))),fun _ _ => by code_refl⟩
def entry1103 : Entry := ⟨(.moment .v (.raw [2,1,1,1,1])),red19013,fun _ _ => by code_refl⟩
def entry1104 : Entry := ⟨(.moment .v (.raw [2,1,1,1])),red19207,fun _ _ => by code_refl⟩
def entry1105 : Entry := ⟨(.moment .v (.raw [2,1,1,2])),red19398,fun _ _ => by code_refl⟩
def entry1106 : Entry := ⟨(.moment .v (.raw [2,1,1])),red19460,fun _ _ => by code_refl⟩
def entry1107 : Entry := ⟨(.moment .v (.raw [2,1,2])),red19529,fun _ _ => by code_refl⟩
def entry1108 : Entry := ⟨(.moment .v (.raw [2,1,3])),red19547,fun _ _ => by code_refl⟩
def entry1109 : Entry := ⟨(.moment .v (.raw [2,1])),red19567,fun _ _ => by code_refl⟩
def entry1110 : Entry := ⟨(.moment .v (.raw [2,2,1,1,1,1])),red18958,fun _ _ => by code_refl⟩
def entry1111 : Entry := ⟨(.moment .v (.raw [2,2,1,1,1])),red19176,fun _ _ => by code_refl⟩
def entry1112 : Entry := ⟨(.moment .v (.raw [2,2,1,1,2])),red19368,fun _ _ => by code_refl⟩
def entry1113 : Entry := ⟨(.moment .v (.raw [2,2,1,1])),red19398,fun _ _ => by code_refl⟩
def entry1114 : Entry := ⟨(.moment .v (.raw [2,2,1,2])),red19511,fun _ _ => by code_refl⟩
def entry1115 : Entry := ⟨(.moment .v (.raw [2,2,1,3])),red19621,fun _ _ => by code_refl⟩
def entry1116 : Entry := ⟨(.moment .v (.raw [2,2,1])),red19529,fun _ _ => by code_refl⟩
def red19690 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k186))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k186))) (.arg (.name .m)))) (.add red19337 (.add red19337 (.add red18893 (.add red19337 (.add red18893 (.add red18893 (.add red18422 red19341)))))))))
def entry1117 : Entry := ⟨(.moment .v (.raw [2,2,2,2])),(.mul .one (.sub red10940 red19690)),fun _ _ => by code_refl⟩
def red19702 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k142))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k142))) (.arg (.name .m)))) (.add red19381 (.add red19381 (.add red18979 red19383)))))
def entry1118 : Entry := ⟨(.moment .v (.raw [2,2,2])),(.mul .one (.sub red10950 red19702)),fun _ _ => by code_refl⟩
def red19714 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k180))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k180))) (.arg (.name .m)))) (.add red19143 (.add red19411 (.add red18668 red19413)))))
def red19716 : Term Key := (.mul .one (.sub red10960 red19714))
def entry1119 : Entry := ⟨(.moment .v (.raw [2,2,3])),red19716,fun _ _ => by code_refl⟩
def red19726 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k177))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k177))) (.arg (.name .m)))) (.add red18893 (.add red19441 (.add red18422 red19443)))))
def red19728 : Term Key := (.mul .one (.sub red10966 red19726))
def entry1120 : Entry := ⟨(.moment .v (.raw [2,2,4])),red19728,fun _ _ => by code_refl⟩
def entry1121 : Entry := ⟨(.moment .v (.raw [2,2])),(.mul .one (.sub red2760 (.mul .one red2767))),fun _ _ => by code_refl⟩
def red19732 : Term Key := (.mul .one (.sub red2776 red2788))
def entry1122 : Entry := ⟨(.moment .v (.raw [2,3])),red19732,fun _ _ => by code_refl⟩
def red19740 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k139))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k139))) (.arg (.name .m)))) (.add red18979 red19476)))
def red19742 : Term Key := (.mul .one (.sub red10976 red19740))
def entry1123 : Entry := ⟨(.moment .v (.raw [2,4])),red19742,fun _ _ => by code_refl⟩
def entry1124 : Entry := ⟨(.moment .v (.raw [2])),(.mul .one (.sub (.mul .one red2750) (.mul .one red2744))),fun _ _ => by code_refl⟩
def entry1125 : Entry := ⟨(.moment .v (.raw [3,1,1,1,1])),red19068,fun _ _ => by code_refl⟩
def entry1126 : Entry := ⟨(.moment .v (.raw [3,1,1,1])),red19237,fun _ _ => by code_refl⟩
def entry1127 : Entry := ⟨(.moment .v (.raw [3,1,1,2])),red19428,fun _ _ => by code_refl⟩
def entry1128 : Entry := ⟨(.moment .v (.raw [3,1,1])),red19462,fun _ _ => by code_refl⟩
def entry1129 : Entry := ⟨(.moment .v (.raw [3,1,2])),red19547,fun _ _ => by code_refl⟩
def entry1130 : Entry := ⟨(.moment .v (.raw [3,1,3])),red19639,fun _ _ => by code_refl⟩
def entry1131 : Entry := ⟨(.moment .v (.raw [3,1])),red19659,fun _ _ => by code_refl⟩
def entry1132 : Entry := ⟨(.moment .v (.raw [3,2,2])),red19716,fun _ _ => by code_refl⟩
def entry1133 : Entry := ⟨(.moment .v (.raw [3,2])),red19732,fun _ _ => by code_refl⟩
def entry1134 : Entry := ⟨(.moment .v (.raw [3,3])),(.mul .one (.sub red2823 red2845)),fun _ _ => by code_refl⟩
def red19754 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k159))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k159))) (.arg (.name .m)))) (.add red19034 red19255)))
def red19756 : Term Key := (.mul .one (.sub red10987 red19754))
def entry1135 : Entry := ⟨(.moment .v (.raw [3,4])),red19756,fun _ _ => by code_refl⟩
def entry1136 : Entry := ⟨(.moment .v (.raw [3])),(.mul .one (.sub (.mul .one red2811) (.mul .one red2805))),fun _ _ => by code_refl⟩
def entry1137 : Entry := ⟨(.moment .v (.raw [4,1,1,1,1])),red19123,fun _ _ => by code_refl⟩
def entry1138 : Entry := ⟨(.moment .v (.raw [4,1,1,1])),red19272,fun _ _ => by code_refl⟩
def entry1139 : Entry := ⟨(.moment .v (.raw [4,1,1,2])),red19458,fun _ _ => by code_refl⟩
def entry1140 : Entry := ⟨(.moment .v (.raw [4,1,1])),red19485,fun _ _ => by code_refl⟩
def entry1141 : Entry := ⟨(.moment .v (.raw [4,1,2])),red19565,fun _ _ => by code_refl⟩
def entry1142 : Entry := ⟨(.moment .v (.raw [4,1,3])),red19657,fun _ _ => by code_refl⟩
def entry1143 : Entry := ⟨(.moment .v (.raw [4,1])),red19674,fun _ _ => by code_refl⟩
def entry1144 : Entry := ⟨(.moment .v (.raw [4,2,2])),red19728,fun _ _ => by code_refl⟩
def entry1145 : Entry := ⟨(.moment .v (.raw [4,2])),red19742,fun _ _ => by code_refl⟩
def entry1146 : Entry := ⟨(.moment .v (.raw [4,3])),red19756,fun _ _ => by code_refl⟩
def red19766 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k187))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k187))) (.arg (.name .m)))) (.add red19089 (.add red19089 red17971))))
def entry1147 : Entry := ⟨(.moment .v (.raw [4,4])),(.mul .one (.sub red10996 red19766)),fun _ _ => by code_refl⟩
def entry1148 : Entry := ⟨(.moment .v (.raw [4])),(.mul .one (.sub (.mul .one red3422) (.mul .one red2863))),fun _ _ => by code_refl⟩
def entry1149 : Entry := ⟨(.moment .v (.raw [])),(.mul .one (.sub (.mul .one red2546) (.mul .one red2553))),fun _ _ => by code_refl⟩
def entry1150 : Entry := ⟨Dict.k8,(.mul .one red11434),fun _ _ => by code_refl⟩
def entry1151 : Entry := ⟨Dict.k11,(.mul .one red11440),fun _ _ => by code_refl⟩
def entry1152 : Entry := ⟨(.moment .v (.square .U .J)),(.mul .one red11440),fun _ _ => by code_refl⟩
def entry1153 : Entry := ⟨Dict.k14,(.mul .one red11446),fun _ _ => by code_refl⟩
def entry1154 : Entry := ⟨Dict.k162,(.mul .one red17831),fun _ _ => by code_refl⟩
def entry1155 : Entry := ⟨Dict.k145,(.mul .one red17836),fun _ _ => by code_refl⟩
def entry1156 : Entry := ⟨Dict.k192,(.mul .one red17841),fun _ _ => by code_refl⟩
def entry1157 : Entry := ⟨Dict.k123,(.mul .one red17846),fun _ _ => by code_refl⟩
def entry1158 : Entry := ⟨Dict.k146,(.mul .one red17851),fun _ _ => by code_refl⟩
def entry1159 : Entry := ⟨Dict.k193,(.mul .one red17856),fun _ _ => by code_refl⟩
def entry1160 : Entry := ⟨Dict.k91,(.mul .one red17805),fun _ _ => by code_refl⟩
def entry1161 : Entry := ⟨(.moment .w (.field .J [2,1,1])),(.mul .one red17841),fun _ _ => by code_refl⟩
def entry1162 : Entry := ⟨(.moment .w (.field .J [2,1])),(.mul .one red17851),fun _ _ => by code_refl⟩
def entry1163 : Entry := ⟨Dict.k194,(.mul .one red17863),fun _ _ => by code_refl⟩
def entry1164 : Entry := ⟨Dict.k98,(.mul .one red17812),fun _ _ => by code_refl⟩
def entry1165 : Entry := ⟨Dict.k106,(.mul .one red17819),fun _ _ => by code_refl⟩
def entry1166 : Entry := ⟨Dict.k195,(.mul .one red17872),fun _ _ => by code_refl⟩
def entry1167 : Entry := ⟨Dict.k6,(.mul .one red11134),fun _ _ => by code_refl⟩
def entry1168 : Entry := ⟨Dict.k161,(.mul .one red17879),fun _ _ => by code_refl⟩
def entry1169 : Entry := ⟨Dict.k143,(.mul .one red17884),fun _ _ => by code_refl⟩
def entry1170 : Entry := ⟨Dict.k188,(.mul .one red17889),fun _ _ => by code_refl⟩
def entry1171 : Entry := ⟨Dict.k121,(.mul .one red17894),fun _ _ => by code_refl⟩
def entry1172 : Entry := ⟨Dict.k144,(.mul .one red17899),fun _ _ => by code_refl⟩
def entry1173 : Entry := ⟨Dict.k189,(.mul .one red17904),fun _ _ => by code_refl⟩
def entry1174 : Entry := ⟨Dict.k89,(.mul .one red17909),fun _ _ => by code_refl⟩
def entry1175 : Entry := ⟨(.moment .w (.field .U [2,1,1])),(.mul .one red17889),fun _ _ => by code_refl⟩
def entry1176 : Entry := ⟨(.moment .w (.field .U [2,1])),(.mul .one red17899),fun _ _ => by code_refl⟩
def entry1177 : Entry := ⟨Dict.k190,(.mul .one red17914),fun _ _ => by code_refl⟩
def entry1178 : Entry := ⟨Dict.k96,(.mul .one red17919),fun _ _ => by code_refl⟩
def entry1179 : Entry := ⟨Dict.k104,(.mul .one red17924),fun _ _ => by code_refl⟩
def entry1180 : Entry := ⟨Dict.k191,(.mul .one red17929),fun _ _ => by code_refl⟩
def entry1181 : Entry := ⟨Dict.k5,(.mul .one red11180),fun _ _ => by code_refl⟩
def entry1182 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,1,1,1])),(.mul .one red18227),fun _ _ => by code_refl⟩
def entry1183 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,1,1])),(.mul .one red18391),fun _ _ => by code_refl⟩
def entry1184 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,1,2])),(.mul .one red18550),fun _ _ => by code_refl⟩
def entry1185 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,1])),(.mul .one (.mul .one red18640)),fun _ _ => by code_refl⟩
def entry1186 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,2])),(.mul .one (.mul .one red18731)),fun _ _ => by code_refl⟩
def entry1187 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1,3])),(.mul .one (.mul .one red18822)),fun _ _ => by code_refl⟩
def entry1188 : Entry := ⟨(.moment .w (.raw [1,1,1,1,1])),(.mul .one red18870),fun _ _ => by code_refl⟩
def entry1189 : Entry := ⟨(.moment .w (.raw [1,1,1,1,2,2])),(.mul .one (.mul .one red18955)),fun _ _ => by code_refl⟩
def entry1190 : Entry := ⟨(.moment .w (.raw [1,1,1,1,2])),(.mul .one red19011),fun _ _ => by code_refl⟩
def entry1191 : Entry := ⟨(.moment .w (.raw [1,1,1,1,3])),(.mul .one red19066),fun _ _ => by code_refl⟩
def entry1192 : Entry := ⟨(.moment .w (.raw [1,1,1,1,4])),(.mul .one red19121),fun _ _ => by code_refl⟩
def entry1193 : Entry := ⟨(.moment .w (.raw [1,1,1,1])),(.mul .one (.mul .one red3000)),fun _ _ => by code_refl⟩
def entry1194 : Entry := ⟨(.moment .w (.raw [1,1,1,2,2])),(.mul .one red19174),fun _ _ => by code_refl⟩
def entry1195 : Entry := ⟨(.moment .w (.raw [1,1,1,2])),(.mul .one (.mul .one red19204)),fun _ _ => by code_refl⟩
def entry1196 : Entry := ⟨(.moment .w (.raw [1,1,1,3])),(.mul .one (.mul .one red19234)),fun _ _ => by code_refl⟩
def entry1197 : Entry := ⟨(.moment .w (.raw [1,1,1,4])),(.mul .one (.mul .one red19269)),fun _ _ => by code_refl⟩
def entry1198 : Entry := ⟨(.moment .w (.raw [1,1,1])),(.mul .one (.mul .one red2344)),fun _ _ => by code_refl⟩
def entry1199 : Entry := ⟨(.moment .w (.raw [1,1,2,1,1,1,1])),(.mul .one red18550),fun _ _ => by code_refl⟩
def entry1200 : Entry := ⟨(.moment .w (.raw [1,1,2,1,1,1])),(.mul .one (.mul .one red18731)),fun _ _ => by code_refl⟩
def entry1201 : Entry := ⟨(.moment .w (.raw [1,1,2,1,1,2])),(.mul .one (.mul .one red18955)),fun _ _ => by code_refl⟩
def entry1202 : Entry := ⟨(.moment .w (.raw [1,1,2,1,1])),(.mul .one red19011),fun _ _ => by code_refl⟩
def entry1203 : Entry := ⟨(.moment .w (.raw [1,1,2,1,2])),(.mul .one red19174),fun _ _ => by code_refl⟩
def entry1204 : Entry := ⟨(.moment .w (.raw [1,1,2,1,3])),(.mul .one red19322),fun _ _ => by code_refl⟩
def entry1205 : Entry := ⟨(.moment .w (.raw [1,1,2,1])),(.mul .one (.mul .one red19204)),fun _ _ => by code_refl⟩
def entry1206 : Entry := ⟨(.moment .w (.raw [1,1,2,2,2])),(.mul .one red19366),fun _ _ => by code_refl⟩
def entry1207 : Entry := ⟨(.moment .w (.raw [1,1,2,2])),(.mul .one red19396),fun _ _ => by code_refl⟩
def entry1208 : Entry := ⟨(.moment .w (.raw [1,1,2,3])),(.mul .one red19426),fun _ _ => by code_refl⟩
def entry1209 : Entry := ⟨(.moment .w (.raw [1,1,2,4])),(.mul .one red19456),fun _ _ => by code_refl⟩
def entry1210 : Entry := ⟨(.moment .w (.raw [1,1,2])),(.mul .one (.mul .one red2418)),fun _ _ => by code_refl⟩
def entry1211 : Entry := ⟨(.moment .w (.raw [1,1,3])),(.mul .one red2471),fun _ _ => by code_refl⟩
def entry1212 : Entry := ⟨(.moment .w (.raw [1,1,4])),(.mul .one red19483),fun _ _ => by code_refl⟩
def entry1213 : Entry := ⟨(.moment .w (.raw [1,1])),(.mul .one (.mul .one red2370)),fun _ _ => by code_refl⟩
def entry1214 : Entry := ⟨(.moment .w (.raw [1,2,1,1,1,1])),(.mul .one (.mul .one red18731)),fun _ _ => by code_refl⟩
def entry1215 : Entry := ⟨(.moment .w (.raw [1,2,1,1,1])),(.mul .one red19011),fun _ _ => by code_refl⟩
def entry1216 : Entry := ⟨(.moment .w (.raw [1,2,1,1,2])),(.mul .one red19174),fun _ _ => by code_refl⟩
def entry1217 : Entry := ⟨(.moment .w (.raw [1,2,1,1])),(.mul .one (.mul .one red19204)),fun _ _ => by code_refl⟩
def entry1218 : Entry := ⟨(.moment .w (.raw [1,2,1,2])),(.mul .one red19396),fun _ _ => by code_refl⟩
def entry1219 : Entry := ⟨(.moment .w (.raw [1,2,1,3])),(.mul .one red19426),fun _ _ => by code_refl⟩
def entry1220 : Entry := ⟨(.moment .w (.raw [1,2,1])),(.mul .one (.mul .one red2418)),fun _ _ => by code_refl⟩
def entry1221 : Entry := ⟨(.moment .w (.raw [1,2,2,2])),(.mul .one (.mul .one red19508)),fun _ _ => by code_refl⟩
def entry1222 : Entry := ⟨(.moment .w (.raw [1,2,2])),(.mul .one (.mul .one red19526)),fun _ _ => by code_refl⟩
def entry1223 : Entry := ⟨(.moment .w (.raw [1,2,3])),(.mul .one (.mul .one red19544)),fun _ _ => by code_refl⟩
def entry1224 : Entry := ⟨(.moment .w (.raw [1,2,4])),(.mul .one (.mul .one red19562)),fun _ _ => by code_refl⟩
def entry1225 : Entry := ⟨(.moment .w (.raw [1,2])),(.mul .one (.mul .one red2706)),fun _ _ => by code_refl⟩
def entry1226 : Entry := ⟨(.moment .w (.raw [1,3,1,1,1,1])),(.mul .one (.mul .one red18822)),fun _ _ => by code_refl⟩
def entry1227 : Entry := ⟨(.moment .w (.raw [1,3,1,1,1])),(.mul .one red19066),fun _ _ => by code_refl⟩
def entry1228 : Entry := ⟨(.moment .w (.raw [1,3,1,1,2])),(.mul .one red19322),fun _ _ => by code_refl⟩
def entry1229 : Entry := ⟨(.moment .w (.raw [1,3,1,1])),(.mul .one (.mul .one red19234)),fun _ _ => by code_refl⟩
def entry1230 : Entry := ⟨(.moment .w (.raw [1,3,1,2])),(.mul .one red19426),fun _ _ => by code_refl⟩
def entry1231 : Entry := ⟨(.moment .w (.raw [1,3,1,3])),(.mul .one red19595),fun _ _ => by code_refl⟩
def entry1232 : Entry := ⟨(.moment .w (.raw [1,3,1])),(.mul .one red2471),fun _ _ => by code_refl⟩
def entry1233 : Entry := ⟨(.moment .w (.raw [1,3,2,2])),(.mul .one (.mul .one red19618)),fun _ _ => by code_refl⟩
def entry1234 : Entry := ⟨(.moment .w (.raw [1,3,2])),(.mul .one (.mul .one red19544)),fun _ _ => by code_refl⟩
def entry1235 : Entry := ⟨(.moment .w (.raw [1,3,3])),(.mul .one (.mul .one red19636)),fun _ _ => by code_refl⟩
def entry1236 : Entry := ⟨(.moment .w (.raw [1,3,4])),(.mul .one (.mul .one red19654)),fun _ _ => by code_refl⟩
def entry1237 : Entry := ⟨(.moment .w (.raw [1,3])),(.mul .one (.mul .one red2727)),fun _ _ => by code_refl⟩
def entry1238 : Entry := ⟨(.moment .w (.raw [1,4])),(.mul .one red19672),fun _ _ => by code_refl⟩
def entry1239 : Entry := ⟨(.moment .w (.raw [1])),(.mul .one (.mul .one red2527)),fun _ _ => by code_refl⟩
def entry1240 : Entry := ⟨(.moment .w (.raw [2,1,1,1,1])),(.mul .one red19011),fun _ _ => by code_refl⟩
def entry1241 : Entry := ⟨(.moment .w (.raw [2,1,1,1])),(.mul .one (.mul .one red19204)),fun _ _ => by code_refl⟩
def entry1242 : Entry := ⟨(.moment .w (.raw [2,1,1,2])),(.mul .one red19396),fun _ _ => by code_refl⟩
def entry1243 : Entry := ⟨(.moment .w (.raw [2,1,1])),(.mul .one (.mul .one red2418)),fun _ _ => by code_refl⟩
def entry1244 : Entry := ⟨(.moment .w (.raw [2,1,2])),(.mul .one (.mul .one red19526)),fun _ _ => by code_refl⟩
def entry1245 : Entry := ⟨(.moment .w (.raw [2,1,3])),(.mul .one (.mul .one red19544)),fun _ _ => by code_refl⟩
def entry1246 : Entry := ⟨(.moment .w (.raw [2,1])),(.mul .one (.mul .one red2706)),fun _ _ => by code_refl⟩
def entry1247 : Entry := ⟨(.moment .w (.raw [2,2,1,1,1,1])),(.mul .one (.mul .one red18955)),fun _ _ => by code_refl⟩
def entry1248 : Entry := ⟨(.moment .w (.raw [2,2,1,1,1])),(.mul .one red19174),fun _ _ => by code_refl⟩
def entry1249 : Entry := ⟨(.moment .w (.raw [2,2,1,1,2])),(.mul .one red19366),fun _ _ => by code_refl⟩
def entry1250 : Entry := ⟨(.moment .w (.raw [2,2,1,1])),(.mul .one red19396),fun _ _ => by code_refl⟩
def entry1251 : Entry := ⟨(.moment .w (.raw [2,2,1,2])),(.mul .one (.mul .one red19508)),fun _ _ => by code_refl⟩
def entry1252 : Entry := ⟨(.moment .w (.raw [2,2,1,3])),(.mul .one (.mul .one red19618)),fun _ _ => by code_refl⟩
def entry1253 : Entry := ⟨(.moment .w (.raw [2,2,1])),(.mul .one (.mul .one red19526)),fun _ _ => by code_refl⟩
def entry1254 : Entry := ⟨(.moment .w (.raw [2,2,2,2])),(.mul .one red19690),fun _ _ => by code_refl⟩
def entry1255 : Entry := ⟨(.moment .w (.raw [2,2,2])),(.mul .one red19702),fun _ _ => by code_refl⟩
def entry1256 : Entry := ⟨(.moment .w (.raw [2,2,3])),(.mul .one red19714),fun _ _ => by code_refl⟩
def entry1257 : Entry := ⟨(.moment .w (.raw [2,2,4])),(.mul .one red19726),fun _ _ => by code_refl⟩
def entry1258 : Entry := ⟨(.moment .w (.raw [2,2])),(.mul .one (.mul .one red2767)),fun _ _ => by code_refl⟩
def entry1259 : Entry := ⟨(.moment .w (.raw [2,3])),(.mul .one red2788),fun _ _ => by code_refl⟩
def entry1260 : Entry := ⟨(.moment .w (.raw [2,4])),(.mul .one red19740),fun _ _ => by code_refl⟩
def entry1261 : Entry := ⟨(.moment .w (.raw [2])),(.mul .one (.mul .one red2744)),fun _ _ => by code_refl⟩
def entry1262 : Entry := ⟨(.moment .w (.raw [3,1,1,1,1])),(.mul .one red19066),fun _ _ => by code_refl⟩
def entry1263 : Entry := ⟨(.moment .w (.raw [3,1,1,1])),(.mul .one (.mul .one red19234)),fun _ _ => by code_refl⟩
def entry1264 : Entry := ⟨(.moment .w (.raw [3,1,1,2])),(.mul .one red19426),fun _ _ => by code_refl⟩
def entry1265 : Entry := ⟨(.moment .w (.raw [3,1,1])),(.mul .one red2471),fun _ _ => by code_refl⟩
def entry1266 : Entry := ⟨(.moment .w (.raw [3,1,2])),(.mul .one (.mul .one red19544)),fun _ _ => by code_refl⟩
def entry1267 : Entry := ⟨(.moment .w (.raw [3,1,3])),(.mul .one (.mul .one red19636)),fun _ _ => by code_refl⟩
def entry1268 : Entry := ⟨(.moment .w (.raw [3,1])),(.mul .one (.mul .one red2727)),fun _ _ => by code_refl⟩
def entry1269 : Entry := ⟨(.moment .w (.raw [3,2,2])),(.mul .one red19714),fun _ _ => by code_refl⟩
def entry1270 : Entry := ⟨(.moment .w (.raw [3,2])),(.mul .one red2788),fun _ _ => by code_refl⟩
def entry1271 : Entry := ⟨(.moment .w (.raw [3,3])),(.mul .one red2845),fun _ _ => by code_refl⟩
def entry1272 : Entry := ⟨(.moment .w (.raw [3,4])),(.mul .one red19754),fun _ _ => by code_refl⟩
def entry1273 : Entry := ⟨(.moment .w (.raw [3])),(.mul .one (.mul .one red2805)),fun _ _ => by code_refl⟩
def entry1274 : Entry := ⟨(.moment .w (.raw [4,1,1,1,1])),(.mul .one red19121),fun _ _ => by code_refl⟩
def entry1275 : Entry := ⟨(.moment .w (.raw [4,1,1,1])),(.mul .one (.mul .one red19269)),fun _ _ => by code_refl⟩
def entry1276 : Entry := ⟨(.moment .w (.raw [4,1,1,2])),(.mul .one red19456),fun _ _ => by code_refl⟩
def entry1277 : Entry := ⟨(.moment .w (.raw [4,1,1])),(.mul .one red19483),fun _ _ => by code_refl⟩
def entry1278 : Entry := ⟨(.moment .w (.raw [4,1,2])),(.mul .one (.mul .one red19562)),fun _ _ => by code_refl⟩
def entry1279 : Entry := ⟨(.moment .w (.raw [4,1,3])),(.mul .one (.mul .one red19654)),fun _ _ => by code_refl⟩
def entry1280 : Entry := ⟨(.moment .w (.raw [4,1])),(.mul .one red19672),fun _ _ => by code_refl⟩
def entry1281 : Entry := ⟨(.moment .w (.raw [4,2,2])),(.mul .one red19726),fun _ _ => by code_refl⟩
def entry1282 : Entry := ⟨(.moment .w (.raw [4,2])),(.mul .one red19740),fun _ _ => by code_refl⟩
def entry1283 : Entry := ⟨(.moment .w (.raw [4,3])),(.mul .one red19754),fun _ _ => by code_refl⟩
def entry1284 : Entry := ⟨(.moment .w (.raw [4,4])),(.mul .one red19766),fun _ _ => by code_refl⟩
def entry1285 : Entry := ⟨(.moment .w (.raw [4])),(.mul .one (.mul .one red2863)),fun _ _ => by code_refl⟩
def entry1286 : Entry := ⟨(.moment .w (.raw [])),(.mul .one (.mul .one red2553)),fun _ _ => by code_refl⟩
def entry1287 : Entry := ⟨Dict.k7,(.mul .one red11417),fun _ _ => by code_refl⟩
def entry1288 : Entry := ⟨Dict.k10,(.mul .one red11421),fun _ _ => by code_refl⟩
def entry1289 : Entry := ⟨(.moment .w (.square .U .J)),(.mul .one red11421),fun _ _ => by code_refl⟩
def entry1290 : Entry := ⟨Dict.k13,(.mul .one red11425),fun _ _ => by code_refl⟩
def entry1291 : Entry := ⟨Dict.k119,(.atom Dict.k119),fun _ _ => by code_refl⟩
def entry1292 : Entry := ⟨(.move 10 3),(.mul (.arg (.name .b)) (.sub red11170 (.mul red3404 red2245))),fun _ _ => by code_refl⟩
def entry1293 : Entry := ⟨(.move 10 4),red11124,fun _ _ => by code_refl⟩
def entry1294 : Entry := ⟨Dict.k114,(.atom Dict.k114),fun _ _ => by code_refl⟩
def entry1295 : Entry := ⟨Dict.k115,(.atom Dict.k115),fun _ _ => by code_refl⟩
def entry1296 : Entry := ⟨Dict.k116,(.atom Dict.k116),fun _ _ => by code_refl⟩
def entry1297 : Entry := ⟨Dict.k117,(.atom Dict.k117),fun _ _ => by code_refl⟩
def entry1298 : Entry := ⟨Dict.k118,(.atom Dict.k118),fun _ _ => by code_refl⟩
def entry1299 : Entry := ⟨Dict.k129,(.atom Dict.k129),fun _ _ => by code_refl⟩
def entry1300 : Entry := ⟨Dict.k130,(.atom Dict.k130),fun _ _ => by code_refl⟩
def entry1301 : Entry := ⟨(.move 11 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3658) (.mul (.arg (.name .B)) red17894)) (.mul red3404 red2374))),fun _ _ => by code_refl⟩
def entry1302 : Entry := ⟨(.move 11 4),(.add (.mul (.sub .one (.arg (.name .B))) red3308) (.mul (.arg (.name .B)) red17846)),fun _ _ => by code_refl⟩
def entry1303 : Entry := ⟨Dict.k124,(.atom Dict.k124),fun _ _ => by code_refl⟩
def entry1304 : Entry := ⟨Dict.k125,(.atom Dict.k125),fun _ _ => by code_refl⟩
def entry1305 : Entry := ⟨Dict.k126,(.atom Dict.k126),fun _ _ => by code_refl⟩
def entry1306 : Entry := ⟨Dict.k127,(.atom Dict.k127),fun _ _ => by code_refl⟩
def entry1307 : Entry := ⟨Dict.k128,(.atom Dict.k128),fun _ _ => by code_refl⟩
def entry1308 : Entry := ⟨(.move 3 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3759) (.mul (.arg (.name .B)) red11180)) (.mul red3404 red2557))),fun _ _ => by code_refl⟩
def entry1309 : Entry := ⟨(.move 4 3),(.mul (.arg (.name .b)) (.sub red11180 (.mul red3404 (.mul .one (.mul .one red2310))))),fun _ _ => by code_refl⟩

#print axioms entry1309
end Erdos1020.Slice.Traces.Moments.Code
