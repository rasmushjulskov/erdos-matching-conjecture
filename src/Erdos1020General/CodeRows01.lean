import Erdos1020General.CodeRows00

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr994 : Term Entry := (.sub (.atom entry1330) (.atom entry486))
def expr1003 : Term Entry := (.div (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry863)) (.atom entry846)) (.arg (.name .m)))
def expr1006 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry846)) (.atom entry739)) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) expr1003) .zero))
def expr1009 : Term Entry := (.sub (.sub expr1006 (.mul (.atom entry1015) (.atom entry863))) (.atom entry486))
def expr1014 : Term Entry := (.sub (.sub expr1006 (.mul (.atom entry863) (.atom entry1015))) (.atom entry486))
def expr1020 : Term Entry := (.sub (.atom entry1331) (.atom entry487))
def expr1030 : Term Entry := (.div (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry808)) (.atom entry840)) (.arg (.name .m)))
def expr1033 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry803)) (.atom entry732)) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) expr1030) .zero))
def expr1036 : Term Entry := (.sub (.sub expr1033 (.mul (.atom entry1015) (.atom entry808))) (.atom entry487))
def expr1041 : Term Entry := (.sub (.sub expr1033 (.mul (.atom entry808) (.atom entry1015))) (.atom entry487))
def expr1047 : Term Entry := (.sub (.atom entry1332) (.atom entry488))
def expr1057 : Term Entry := (.div (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry777)) (.atom entry837)) (.arg (.name .m)))
def expr1060 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry773)) (.atom entry729)) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) expr1057) .zero))
def expr1063 : Term Entry := (.sub (.sub expr1060 (.mul (.atom entry1015) (.atom entry777))) (.atom entry488))
def expr1068 : Term Entry := (.sub (.sub expr1060 (.mul (.atom entry777) (.atom entry1015))) (.atom entry488))
def expr1074 : Term Entry := (.sub (.atom entry1333) (.atom entry489))
def expr1081 : Term Entry := (.sub (.sub (.add (.atom entry1268) (.mul expr202 (.atom entry1131))) (.mul (.atom entry1015) (.atom entry1013))) (.atom entry489))
def expr1090 : Term Entry := (.sub (.sub (.add (.atom entry1237) (.mul expr202 (.atom entry1100))) (.mul (.atom entry1013) (.atom entry1015))) (.atom entry489))
def expr1096 : Term Entry := (.sub (.atom entry1334) (.atom entry490))
def expr1103 : Term Entry := (.sub (.sub (.add (.atom entry1270) (.mul expr202 (.atom entry1133))) (.mul (.atom entry1015) (.atom entry1014))) (.atom entry490))
def expr1112 : Term Entry := (.sub (.sub (.add (.atom entry1259) (.mul expr202 (.atom entry1122))) (.mul (.atom entry1014) (.atom entry1015))) (.atom entry490))
def expr1118 : Term Entry := (.sub (.atom entry1335) (.atom entry491))
def expr1125 : Term Entry := (.sub (.sub (.add (.atom entry1271) (.mul expr202 (.atom entry1134))) (.mul (.atom entry1015) (.atom entry1015))) (.atom entry491))
def expr1127 : Term Entry := (.add expr1118 (.mul (.arg (.name .lo)) expr1125))
def expr1132 : Term Entry := (.sub (.atom entry1292) (.atom entry424))
def expr1136 : Term Entry := (.sub (.sub (.add expr872 .zero) (.mul (.atom entry833) (.atom entry1016))) (.atom entry424))
def expr1141 : Term Entry := (.sub (.sub (.add expr872 .zero) (.mul (.atom entry1016) (.atom entry833))) (.atom entry424))
def expr1147 : Term Entry := (.sub (.atom entry1293) (.atom entry425))
def expr1150 : Term Entry := (.sub (.sub (.atom entry833) (.mul (.atom entry833) (.atom entry863))) (.atom entry425))
def expr1155 : Term Entry := (.sub (.sub (.atom entry833) (.mul (.atom entry863) (.atom entry833))) (.atom entry425))
def expr1161 : Term Entry := (.sub (.atom entry1294) (.atom entry426))
def expr1162 : Term Entry := (.mul (.atom entry833) (.atom entry808))
def expr1164 : Term Entry := (.sub (.sub (.atom entry815) expr1162) (.atom entry426))
def expr1167 : Term Entry := (.mul (.atom entry808) (.atom entry833))
def expr1169 : Term Entry := (.sub (.sub (.atom entry791) expr1167) (.atom entry426))
def expr1175 : Term Entry := (.sub (.atom entry1295) (.atom entry427))
def expr1176 : Term Entry := (.mul (.atom entry833) (.atom entry777))
def expr1178 : Term Entry := (.sub (.sub (.atom entry812) expr1176) (.atom entry427))
def expr1181 : Term Entry := (.mul (.atom entry777) (.atom entry833))
def expr1183 : Term Entry := (.sub (.sub (.atom entry771) expr1181) (.atom entry427))
def baseBlocks112 : List (Term Entry) := [
  (.div (.add (.add expr736 (.mul (.arg (.name .lo)) expr739)) (.add expr736 (.mul (.arg (.name .lo)) expr744))) (.nat 2)), (.div (.add expr756 expr756) (.nat 2)),
  (.div (.add (.add expr761 (.mul (.arg (.name .lo)) expr768)) (.add expr761 (.mul (.arg (.name .lo)) expr773))) (.nat 2)), (.div (.add (.add expr779 (.mul (.arg (.name .lo)) expr788)) (.add expr779 (.mul (.arg (.name .lo)) expr793))) (.nat 2)),
  (.div (.add (.add expr798 (.mul (.arg (.name .lo)) expr803)) (.add expr798 (.mul (.arg (.name .lo)) expr808))) (.nat 2)), (.div (.add (.add expr813 (.mul (.arg (.name .lo)) expr823)) (.add expr813 (.mul (.arg (.name .lo)) expr828))) (.nat 2)),
  (.div (.add expr843 expr843) (.nat 2)), (.div (.add (.add expr848 (.mul (.arg (.name .lo)) expr856)) (.add expr848 (.mul (.arg (.name .lo)) expr861))) (.nat 2)),
  (.div (.add (.add expr867 (.mul (.arg (.name .lo)) expr881)) (.add expr867 (.mul (.arg (.name .lo)) expr886))) (.nat 2)), (.div (.add (.add expr891 (.mul (.arg (.name .lo)) expr901)) (.add expr891 (.mul (.arg (.name .lo)) expr906))) (.nat 2)),
  (.div (.add (.add expr912 (.mul (.arg (.name .lo)) expr928)) (.add expr912 (.mul (.arg (.name .lo)) expr933))) (.nat 2)), (.div (.add (.add expr939 (.mul (.arg (.name .lo)) expr946)) (.add expr939 (.mul (.arg (.name .lo)) expr955))) (.nat 2)),
  (.div (.add expr970 expr970) (.nat 2)), (.div (.add (.add expr975 (.mul (.arg (.name .lo)) expr983)) (.add expr975 (.mul (.arg (.name .lo)) expr988))) (.nat 2)),
  (.div (.add (.add expr994 (.mul (.arg (.name .lo)) expr1009)) (.add expr994 (.mul (.arg (.name .lo)) expr1014))) (.nat 2)), (.div (.add (.add expr1020 (.mul (.arg (.name .lo)) expr1036)) (.add expr1020 (.mul (.arg (.name .lo)) expr1041))) (.nat 2)),
  (.div (.add (.add expr1047 (.mul (.arg (.name .lo)) expr1063)) (.add expr1047 (.mul (.arg (.name .lo)) expr1068))) (.nat 2)), (.div (.add (.add expr1074 (.mul (.arg (.name .lo)) expr1081)) (.add expr1074 (.mul (.arg (.name .lo)) expr1090))) (.nat 2)),
  (.div (.add (.add expr1096 (.mul (.arg (.name .lo)) expr1103)) (.add expr1096 (.mul (.arg (.name .lo)) expr1112))) (.nat 2)), (.div (.add expr1127 expr1127) (.nat 2)),
  (.div (.add (.add expr1132 (.mul (.arg (.name .lo)) expr1136)) (.add expr1132 (.mul (.arg (.name .lo)) expr1141))) (.nat 2)), (.div (.add (.add expr1147 (.mul (.arg (.name .lo)) expr1150)) (.add expr1147 (.mul (.arg (.name .lo)) expr1155))) (.nat 2)),
  (.div (.add (.add expr1161 (.mul (.arg (.name .lo)) expr1164)) (.add expr1161 (.mul (.arg (.name .lo)) expr1169))) (.nat 2)), (.div (.add (.add expr1175 (.mul (.arg (.name .lo)) expr1178)) (.add expr1175 (.mul (.arg (.name .lo)) expr1183))) (.nat 2))]
def expr1188 : Term Entry := (.sub (.atom entry1296) (.atom entry428))
def expr1195 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry815)) (.atom entry735)) (.arg (.name .m)))) (.add expr177 .zero))
def expr1198 : Term Entry := (.sub (.sub expr1195 (.mul (.atom entry833) (.atom entry1013))) (.atom entry428))
def expr1203 : Term Entry := (.sub (.sub expr1195 (.mul (.atom entry1013) (.atom entry833))) (.atom entry428))
def expr1209 : Term Entry := (.sub (.atom entry1297) (.atom entry429))
def expr1218 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry833)) (.atom entry827)) (.arg (.name .m)))
def expr1220 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) expr1218) .zero)
def expr1221 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry827)) (.atom entry736)) (.arg (.name .m)))) expr1220)
def expr1224 : Term Entry := (.sub (.sub expr1221 (.mul (.atom entry833) (.atom entry1014))) (.atom entry429))
def expr1229 : Term Entry := (.sub (.sub expr1221 (.mul (.atom entry1014) (.atom entry833))) (.atom entry429))
def expr1235 : Term Entry := (.sub (.atom entry1298) (.atom entry430))
def expr1245 : Term Entry := (.div (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry833)) (.atom entry842)) (.arg (.name .m)))
def expr1248 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry829)) (.atom entry737)) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) expr1245) .zero))
def expr1251 : Term Entry := (.sub (.sub expr1248 (.mul (.atom entry833) (.atom entry1015))) (.atom entry430))
def expr1256 : Term Entry := (.sub (.sub expr1248 (.mul (.atom entry1015) (.atom entry833))) (.atom entry430))
def expr1262 : Term Entry := (.sub (.atom entry1291) (.atom entry422))
def expr1263 : Term Entry := (.mul (.atom entry833) (.atom entry833))
def expr1265 : Term Entry := (.sub (.sub (.atom entry827) expr1263) (.atom entry422))
def expr1267 : Term Entry := (.add expr1262 (.mul (.arg (.name .lo)) expr1265))
def expr1272 : Term Entry := (.sub (.atom entry1301) (.atom entry436))
def expr1276 : Term Entry := (.sub (.sub expr838 (.mul (.atom entry1012) (.atom entry1016))) (.atom entry436))
def expr1281 : Term Entry := (.sub (.sub expr838 (.mul (.atom entry1016) (.atom entry1012))) (.atom entry436))
def expr1287 : Term Entry := (.sub (.atom entry1302) (.atom entry437))
def expr1290 : Term Entry := (.add expr707 (.add expr63 (.add expr63 expr877)))
def expr1293 : Term Entry := (.sub (.sub expr1290 (.mul (.atom entry1012) (.atom entry863))) (.atom entry437))
def expr1298 : Term Entry := (.sub (.sub expr1290 (.mul (.atom entry863) (.atom entry1012))) (.atom entry437))
def expr1304 : Term Entry := (.sub (.atom entry1303) (.atom entry438))
def expr1307 : Term Entry := (.add expr818 (.add expr108 (.add expr108 (.add expr127 .zero))))
def expr1308 : Term Entry := (.mul (.atom entry1012) (.atom entry808))
def expr1310 : Term Entry := (.sub (.sub expr1307 expr1308) (.atom entry438))
def expr1313 : Term Entry := (.mul (.atom entry808) (.atom entry1012))
def expr1315 : Term Entry := (.sub (.sub expr1307 expr1313) (.atom entry438))
def expr1321 : Term Entry := (.sub (.atom entry1304) (.atom entry439))
def expr1329 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry759)) (.atom entry752)) (.arg (.name .m)))
def expr1330 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr1329)
def expr1333 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry752)) (.atom entry726)) (.arg (.name .m)))) (.add expr1330 (.add expr1330 expr924)))
def expr1334 : Term Entry := (.mul (.atom entry1012) (.atom entry777))
def expr1336 : Term Entry := (.sub (.sub expr1333 expr1334) (.atom entry439))
def expr1339 : Term Entry := (.mul (.atom entry777) (.atom entry1012))
def expr1341 : Term Entry := (.sub (.sub expr1333 expr1339) (.atom entry439))
def expr1347 : Term Entry := (.sub (.atom entry1305) (.atom entry440))
def expr1351 : Term Entry := (.add (.atom entry1198) (.mul expr202 (.atom entry1061)))
def expr1354 : Term Entry := (.sub (.sub expr1351 (.mul (.atom entry1012) (.atom entry1013))) (.atom entry440))
def expr1359 : Term Entry := (.sub (.sub expr1351 (.mul (.atom entry1013) (.atom entry1012))) (.atom entry440))
def expr1365 : Term Entry := (.sub (.atom entry1306) (.atom entry441))
def expr1372 : Term Entry := (.sub (.sub (.add (.atom entry1210) (.mul expr202 (.atom entry1073))) (.mul (.atom entry1012) (.atom entry1014))) (.atom entry441))
def expr1381 : Term Entry := (.sub (.sub (.add (.atom entry1243) (.mul expr202 (.atom entry1106))) (.mul (.atom entry1014) (.atom entry1012))) (.atom entry441))
def expr1387 : Term Entry := (.sub (.atom entry1307) (.atom entry442))
def expr1394 : Term Entry := (.sub (.sub (.add (.atom entry1211) (.mul expr202 (.atom entry1074))) (.mul (.atom entry1012) (.atom entry1015))) (.atom entry442))
def expr1403 : Term Entry := (.sub (.sub (.add (.atom entry1265) (.mul expr202 (.atom entry1128))) (.mul (.atom entry1015) (.atom entry1012))) (.atom entry442))
def expr1409 : Term Entry := (.sub (.atom entry1299) (.atom entry433))
def expr1418 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry815)) (.atom entry784)) (.arg (.name .m)))
def expr1419 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr1418)
def expr1422 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry812)) (.atom entry734)) (.arg (.name .m)))) (.add expr1419 (.add expr1419 expr1220)))
def expr1423 : Term Entry := (.mul (.atom entry1012) (.atom entry833))
def expr1425 : Term Entry := (.sub (.sub expr1422 expr1423) (.atom entry433))
def expr1428 : Term Entry := (.mul (.atom entry833) (.atom entry1012))
def expr1430 : Term Entry := (.sub (.sub expr1422 expr1428) (.atom entry433))
def expr1436 : Term Entry := (.sub (.atom entry1300) (.atom entry434))
def expr1441 : Term Entry := (.mul (.atom entry1012) (.atom entry1012))
def expr1443 : Term Entry := (.sub (.sub (.add (.atom entry1193) (.mul expr202 (.atom entry1056))) expr1441) (.atom entry434))
def expr1445 : Term Entry := (.add expr1436 (.mul (.arg (.name .lo)) expr1443))
def expr1449 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr619) expr612)
def expr1459 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr651) expr648)
def expr1475 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr695) expr692)
def expr1497 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr754) expr750)
def baseBlocks136 : List (Term Entry) := [
  (.div (.add (.add expr1188 (.mul (.arg (.name .lo)) expr1198)) (.add expr1188 (.mul (.arg (.name .lo)) expr1203))) (.nat 2)), (.div (.add (.add expr1209 (.mul (.arg (.name .lo)) expr1224)) (.add expr1209 (.mul (.arg (.name .lo)) expr1229))) (.nat 2)),
  (.div (.add (.add expr1235 (.mul (.arg (.name .lo)) expr1251)) (.add expr1235 (.mul (.arg (.name .lo)) expr1256))) (.nat 2)), (.div (.add expr1267 expr1267) (.nat 2)),
  (.div (.add (.add expr1272 (.mul (.arg (.name .lo)) expr1276)) (.add expr1272 (.mul (.arg (.name .lo)) expr1281))) (.nat 2)), (.div (.add (.add expr1287 (.mul (.arg (.name .lo)) expr1293)) (.add expr1287 (.mul (.arg (.name .lo)) expr1298))) (.nat 2)),
  (.div (.add (.add expr1304 (.mul (.arg (.name .lo)) expr1310)) (.add expr1304 (.mul (.arg (.name .lo)) expr1315))) (.nat 2)), (.div (.add (.add expr1321 (.mul (.arg (.name .lo)) expr1336)) (.add expr1321 (.mul (.arg (.name .lo)) expr1341))) (.nat 2)),
  (.div (.add (.add expr1347 (.mul (.arg (.name .lo)) expr1354)) (.add expr1347 (.mul (.arg (.name .lo)) expr1359))) (.nat 2)), (.div (.add (.add expr1365 (.mul (.arg (.name .lo)) expr1372)) (.add expr1365 (.mul (.arg (.name .lo)) expr1381))) (.nat 2)),
  (.div (.add (.add expr1387 (.mul (.arg (.name .lo)) expr1394)) (.add expr1387 (.mul (.arg (.name .lo)) expr1403))) (.nat 2)), (.div (.add (.add expr1409 (.mul (.arg (.name .lo)) expr1425)) (.add expr1409 (.mul (.arg (.name .lo)) expr1430))) (.nat 2)),
  (.div (.add expr1445 expr1445) (.nat 2)), (.div (.add expr1449 expr1449) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr637) expr626) (.sub (.mul (.arg (.name .hi)) expr642) expr626)) (.nat 2)), (.div (.add expr1459 expr1459) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr667) expr658) (.sub (.mul (.arg (.name .hi)) expr672) expr658)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr681) expr678) (.sub (.mul (.arg (.name .hi)) expr686) expr678)) (.nat 2)),
  (.div (.add expr1475 expr1475) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr711) expr702) (.sub (.mul (.arg (.name .hi)) expr716) expr702)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr725) expr722) (.sub (.mul (.arg (.name .hi)) expr730) expr722)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr739) expr736) (.sub (.mul (.arg (.name .hi)) expr744) expr736)) (.nat 2)),
  (.div (.add expr1497 expr1497) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr768) expr761) (.sub (.mul (.arg (.name .hi)) expr773) expr761)) (.nat 2))]
def expr1525 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr841) expr834)
def expr1559 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr968) expr961)
def expr1599 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr1125) expr1118)
def baseBlocks160 : List (Term Entry) := [
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr788) expr779) (.sub (.mul (.arg (.name .hi)) expr793) expr779)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr803) expr798) (.sub (.mul (.arg (.name .hi)) expr808) expr798)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr823) expr813) (.sub (.mul (.arg (.name .hi)) expr828) expr813)) (.nat 2)), (.div (.add expr1525 expr1525) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr856) expr848) (.sub (.mul (.arg (.name .hi)) expr861) expr848)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr881) expr867) (.sub (.mul (.arg (.name .hi)) expr886) expr867)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr901) expr891) (.sub (.mul (.arg (.name .hi)) expr906) expr891)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr928) expr912) (.sub (.mul (.arg (.name .hi)) expr933) expr912)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr946) expr939) (.sub (.mul (.arg (.name .hi)) expr955) expr939)) (.nat 2)), (.div (.add expr1559 expr1559) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr983) expr975) (.sub (.mul (.arg (.name .hi)) expr988) expr975)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1009) expr994) (.sub (.mul (.arg (.name .hi)) expr1014) expr994)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1036) expr1020) (.sub (.mul (.arg (.name .hi)) expr1041) expr1020)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1063) expr1047) (.sub (.mul (.arg (.name .hi)) expr1068) expr1047)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1081) expr1074) (.sub (.mul (.arg (.name .hi)) expr1090) expr1074)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1103) expr1096) (.sub (.mul (.arg (.name .hi)) expr1112) expr1096)) (.nat 2)),
  (.div (.add expr1599 expr1599) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1136) expr1132) (.sub (.mul (.arg (.name .hi)) expr1141) expr1132)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1150) expr1147) (.sub (.mul (.arg (.name .hi)) expr1155) expr1147)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1164) expr1161) (.sub (.mul (.arg (.name .hi)) expr1169) expr1161)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1178) expr1175) (.sub (.mul (.arg (.name .hi)) expr1183) expr1175)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1198) expr1188) (.sub (.mul (.arg (.name .hi)) expr1203) expr1188)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1224) expr1209) (.sub (.mul (.arg (.name .hi)) expr1229) expr1209)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1251) expr1235) (.sub (.mul (.arg (.name .hi)) expr1256) expr1235)) (.nat 2))]
def expr1645 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr1265) expr1262)
def expr1697 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr1443) expr1436)
def expr1701 : Term Entry := (.mul (.mul .one .one) (.atom entry1286))
def expr1703 : Term Entry := (.div (.add expr1701 expr1701) (.nat 2))
def expr1704 : Term Entry := (.mul (.mul .one .one) (.atom entry1239))
def expr1706 : Term Entry := (.div (.add expr1704 expr1704) (.nat 2))
def expr1707 : Term Entry := (.mul (.mul .one .one) (.atom entry1213))
def expr1709 : Term Entry := (.div (.add expr1707 expr1707) (.nat 2))
def expr1710 : Term Entry := (.mul (.mul .one .one) (.atom entry1198))
def expr1712 : Term Entry := (.div (.add expr1710 expr1710) (.nat 2))
def expr1713 : Term Entry := (.mul (.mul .one .one) (.atom entry1193))
def expr1715 : Term Entry := (.div (.add expr1713 expr1713) (.nat 2))
def expr1717 : Term Entry := (.mul (.mul .one .one) (.atom entry1188))
def expr1719 : Term Entry := (.div (.add expr1717 expr1717) (.nat 2))
def expr1721 : Term Entry := (.mul (.mul .one .one) (.atom entry1185))
def expr1723 : Term Entry := (.div (.add expr1721 expr1721) (.nat 2))
def expr1724 : Term Entry := (.mul (.mul .one .one) (.atom entry1225))
def expr1726 : Term Entry := (.div (.add expr1724 expr1724) (.nat 2))
def expr1729 : Term Entry := (.mul (.mul .one .one) (.atom entry1210))
def expr1731 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1220)) expr1729) (.nat 2))
def expr1735 : Term Entry := (.mul (.mul .one .one) (.atom entry1195))
def expr1737 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1217)) expr1735) (.nat 2))
def expr1741 : Term Entry := (.mul (.mul .one .one) (.atom entry1190))
def expr1743 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1215)) expr1741) (.nat 2))
def baseBlocks184 : List (Term Entry) := [
  (.div (.add expr1645 expr1645) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1276) expr1272) (.sub (.mul (.arg (.name .hi)) expr1281) expr1272)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1293) expr1287) (.sub (.mul (.arg (.name .hi)) expr1298) expr1287)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1310) expr1304) (.sub (.mul (.arg (.name .hi)) expr1315) expr1304)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1336) expr1321) (.sub (.mul (.arg (.name .hi)) expr1341) expr1321)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1354) expr1347) (.sub (.mul (.arg (.name .hi)) expr1359) expr1347)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1372) expr1365) (.sub (.mul (.arg (.name .hi)) expr1381) expr1365)) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr1394) expr1387) (.sub (.mul (.arg (.name .hi)) expr1403) expr1387)) (.nat 2)),
  (.div (.add (.sub (.mul (.arg (.name .hi)) expr1425) expr1409) (.sub (.mul (.arg (.name .hi)) expr1430) expr1409)) (.nat 2)), (.div (.add expr1697 expr1697) (.nat 2)),
  expr1703, expr1706,
  expr1709, expr1709,
  expr1712, expr1715,
  expr1712, expr1715,
  expr1719, expr1723,
  expr1726, expr1731,
  expr1737, expr1743]
def expr1745 : Term Entry := (.mul (.mul .one .one) (.atom entry1218))
def expr1747 : Term Entry := (.div (.add expr1745 expr1745) (.nat 2))
def expr1748 : Term Entry := (.mul (.mul .one .one) (.atom entry1261))
def expr1750 : Term Entry := (.div (.add expr1748 expr1748) (.nat 2))
def expr1751 : Term Entry := (.mul (.mul .one .one) (.atom entry1246))
def expr1753 : Term Entry := (.div (.add expr1751 expr1724) (.nat 2))
def expr1754 : Term Entry := (.mul (.mul .one .one) (.atom entry1243))
def expr1756 : Term Entry := (.div (.add expr1754 expr1729) (.nat 2))
def expr1760 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1241)) expr1735) (.nat 2))
def expr1764 : Term Entry := (.mul (.mul .one .one) (.atom entry1222))
def expr1766 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1244)) expr1764) (.nat 2))
def expr1767 : Term Entry := (.mul (.mul .one .one) (.atom entry1258))
def expr1769 : Term Entry := (.div (.add expr1767 expr1767) (.nat 2))
def expr1770 : Term Entry := (.mul (.mul .one .one) (.atom entry1273))
def expr1772 : Term Entry := (.div (.add expr1770 expr1770) (.nat 2))
def expr1774 : Term Entry := (.mul (.mul .one .one) (.atom entry1237))
def expr1776 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1268)) expr1774) (.nat 2))
def expr1778 : Term Entry := (.mul (.mul .one .one) (.atom entry1211))
def expr1780 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1265)) expr1778) (.nat 2))
def expr1784 : Term Entry := (.mul (.mul .one .one) (.atom entry1196))
def expr1786 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1263)) expr1784) (.nat 2))
def expr1792 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1266)) (.mul (.mul .one .one) (.atom entry1223))) (.nat 2))
def expr1796 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1270)) (.mul (.mul .one .one) (.atom entry1259))) (.nat 2))
def expr1797 : Term Entry := (.mul (.mul .one .one) (.atom entry1271))
def expr1799 : Term Entry := (.div (.add expr1797 expr1797) (.nat 2))
def expr1800 : Term Entry := (.mul (.mul .one .one) (.atom entry1181))
def expr1802 : Term Entry := (.div (.add expr1800 expr1800) (.nat 2))
def expr1803 : Term Entry := (.mul (.mul .one .one) (.atom entry1174))
def expr1805 : Term Entry := (.div (.add expr1803 expr1803) (.nat 2))
def expr1806 : Term Entry := (.mul (.mul .one .one) (.atom entry1171))
def expr1808 : Term Entry := (.div (.add expr1806 expr1806) (.nat 2))
def expr1809 : Term Entry := (.mul (.mul .one .one) (.atom entry1169))
def expr1811 : Term Entry := (.div (.add expr1809 expr1809) (.nat 2))
def expr1812 : Term Entry := (.mul (.mul .one .one) (.atom entry1172))
def expr1814 : Term Entry := (.div (.add expr1812 expr1812) (.nat 2))
def expr1815 : Term Entry := (.mul (.mul .one .one) (.atom entry1178))
def expr1817 : Term Entry := (.div (.add expr1815 expr1815) (.nat 2))

#print axioms expr1817
end Erdos1020.Slice.Traces.Moments.Code
