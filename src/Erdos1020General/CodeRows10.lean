import Erdos1020General.CodeRows09

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr7276 : Term Entry := (.add (.sub (.mul expr263 expr7107) (.mul (.arg (.name .Cu)) expr7172)) expr7245)
def expr7282 : Term Entry := (.add (.add (.mul expr271 expr7095) (.mul (.arg (.name .Ju)) expr7110)) expr7119)
def expr7288 : Term Entry := (.add (.add (.mul expr271 expr7100) (.mul (.arg (.name .Ju)) expr7113)) expr7230)
def expr7294 : Term Entry := (.add (.add (.mul expr271 expr7107) (.mul (.arg (.name .Ju)) expr7172)) expr7245)
def expr7301 : Term Entry := (.sub (.add (.mul expr277 expr7095) (.mul expr279 expr7110)) (.mul (.nat 2) expr7119))
def expr7308 : Term Entry := (.sub (.add (.mul expr277 expr7100) (.mul expr279 expr7113)) (.mul (.nat 2) expr7230))
def expr7315 : Term Entry := (.sub (.add (.mul expr277 expr7107) (.mul expr279 expr7172)) (.mul (.nat 2) expr7245))
def expr7320 : Term Entry := (.sub (.atom entry1171) (.add expr73 expr91))
def expr7328 : Term Entry := (.sub (.atom entry1176) (.add expr137 expr155))
def baseBlocks1888 : List (Term Entry) := [
  (.div (.add expr7225 expr7225) (.nat 2)), expr7115,
  expr7174, (.div (.add (.add expr7228 expr7230) (.add expr7228 expr7230)) (.nat 2)),
  (.div (.add (.sub (.atom entry1244) expr7185) (.sub (.atom entry1253) (.add expr7196 (.add expr1245 (.add expr7183 expr7156))))) (.nat 2)), (.div (.add expr7240 expr7240) (.nat 2)),
  (.div (.add (.add expr7243 expr7245) (.add expr7243 expr7245)) (.nat 2)), (.div (.add expr7250 expr7250) (.nat 2)),
  (.div (.add expr7254 expr7254) (.nat 2)), (.div (.add expr7258 expr7258) (.nat 2)),
  (.div (.add expr7264 expr7264) (.nat 2)), (.div (.add expr7270 expr7270) (.nat 2)),
  (.div (.add expr7276 expr7276) (.nat 2)), (.div (.add expr7282 expr7282) (.nat 2)),
  (.div (.add expr7288 expr7288) (.nat 2)), (.div (.add expr7294 expr7294) (.nat 2)),
  (.div (.add expr7301 expr7301) (.nat 2)), (.div (.add expr7308 expr7308) (.nat 2)),
  (.div (.add expr7315 expr7315) (.nat 2)), (.div (.add (.sub (.atom entry1174) expr47) (.sub (.atom entry1174) expr47)) (.nat 2)),
  (.div (.add expr7320 expr7320) (.nat 2)), (.div (.add (.sub (.atom entry1169) expr158) (.sub (.atom entry1169) expr158)) (.nat 2)),
  (.div (.add (.sub (.atom entry1178) expr91) (.sub (.atom entry1178) expr91)) (.nat 2)), (.div (.add expr7328 expr7328) (.nat 2))]
def expr7331 : Term Entry := (.add (.sub (.atom entry1179) expr155) expr259)
def expr7335 : Term Entry := (.div (.add (.atom entry1340) (.atom entry1340)) (.nat 2))
def expr7337 : Term Entry := (.div (.add (.atom entry1341) (.atom entry1341)) (.nat 2))
def expr7339 : Term Entry := (.div (.add (.atom entry1342) (.atom entry1342)) (.nat 2))
def expr7341 : Term Entry := (.div (.add (.atom entry1343) (.atom entry1343)) (.nat 2))
def expr7344 : Term Entry := (.div (.add (.atom entry1344) (.atom entry1344)) (.nat 2))
def expr7352 : Term Entry := (.add (.sub .one (.arg (.name .B))) (.mul expr21 (.sub .one (.atom entry416))))
def expr7355 : Term Entry := (.div (.mul (.arg (.name .fac)) (.sub .one expr7352)) (.arg (.name .b)))
def expr7360 : Term Entry := (.div (.arg (.name .N)) (.add expr9 .one))
def expr7365 : Term Entry := (.neg (.div (.mul (.arg (.name .fac)) (.sub expr7352 (.mul (.mul (.add (.sub .one (.arg (.name .B))) (.mul (.arg (.name .B)) (.div .one (.arg (.name .r))))) expr212) expr7360))) (.arg (.name .b))))
def expr7371 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1341)) (.atom entry1342)) (.mul (.mul expr7355 expr7365) (.atom entry1340)))
def expr7377 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1342)) (.atom entry1343)) (.mul (.mul expr7355 expr7365) (.atom entry1341)))
def expr7383 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1343)) (.atom entry1344)) (.mul (.mul expr7355 expr7365) (.atom entry1342)))
def expr7385 : Term Entry := (.div (.add expr7383 expr7383) (.nat 2))
def expr7389 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1344)) (.atom entry1345)) (.mul (.mul expr7355 expr7365) (.atom entry1343)))
def expr7395 : Term Entry := (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1345)) (.atom entry1346)) (.mul (.mul expr7355 expr7365) (.atom entry1344)))
def expr7398 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1338))
def expr7401 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1339))
def expr7404 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1340))
def expr7406 : Term Entry := (.div (.add expr7404 expr7404) (.nat 2))
def expr7407 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1341))
def expr7409 : Term Entry := (.div (.add expr7407 expr7407) (.nat 2))
def expr7410 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1342))
def expr7412 : Term Entry := (.div (.add expr7410 expr7410) (.nat 2))
def baseBlocks1912 : List (Term Entry) := [
  (.div (.add expr7331 expr7331) (.nat 2)), expr7335,
  expr7337, expr7339,
  expr7339, expr7341,
  expr7344, expr7341,
  expr7344, (.div (.add (.atom entry1345) (.atom entry1345)) (.nat 2)),
  (.div (.add (.atom entry1346) (.atom entry1346)) (.nat 2)), (.div (.add expr7371 expr7371) (.nat 2)),
  (.div (.add expr7377 expr7377) (.nat 2)), expr7385,
  expr7385, (.div (.add expr7389 expr7389) (.nat 2)),
  (.div (.add expr7395 expr7395) (.nat 2)), (.div (.add expr7398 expr7398) (.nat 2)),
  (.div (.add expr7401 expr7401) (.nat 2)), expr7406,
  expr7406, expr7409,
  expr7412, expr7409]
def expr7413 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1343))
def expr7416 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.atom entry1344))
def expr7423 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1339)) (.atom entry1340)) (.mul (.mul expr7355 expr7365) (.atom entry1338))))
def expr7430 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub (.sub (.mul (.add expr7355 expr7365) (.atom entry1340)) (.atom entry1341)) (.mul (.mul expr7355 expr7365) (.atom entry1339))))
def expr7433 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr7371)
def expr7435 : Term Entry := (.div (.add expr7433 expr7433) (.nat 2))
def expr7436 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr7377)
def expr7439 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr7383)
def expr7443 : Term Entry := (.sub (.mul (.atom entry1340) (.atom entry1342)) expr2339)
def expr7446 : Term Entry := (.mul (.atom entry1340) (.atom entry1343))
def expr7452 : Term Entry := (.sub (.mul (.atom entry1340) (.atom entry1344)) expr2427)
def expr7456 : Term Entry := (.div (.add (.mul .one .one) (.mul .one .one)) (.nat 2))
def expr7458 : Term Entry := (.div (.add (.mul (.atom entry416) .one) (.mul .one (.atom entry416))) (.nat 2))
def expr7460 : Term Entry := (.div (.add expr1899 expr1899) (.nat 2))
def expr7462 : Term Entry := (.div (.add (.mul (.atom entry1358) .one) (.mul .one (.atom entry1358))) (.nat 2))
def expr7464 : Term Entry := (.div (.add expr1941 expr1943) (.nat 2))
def expr7466 : Term Entry := (.div (.add expr1947 expr1947) (.nat 2))
def expr7468 : Term Entry := (.div (.add (.mul (.atom entry1341) .one) (.mul .one (.atom entry1341))) (.nat 2))
def expr7470 : Term Entry := (.div (.add expr2299 expr2301) (.nat 2))
def expr7472 : Term Entry := (.div (.add expr2305 expr2307) (.nat 2))
def expr7474 : Term Entry := (.div (.add expr2339 expr2339) (.nat 2))
def expr7476 : Term Entry := (.div (.add (.mul (.atom entry1342) .one) (.mul .one (.atom entry1342))) (.nat 2))
def expr7478 : Term Entry := (.div (.add expr2381 expr2383) (.nat 2))
def baseBlocks1936 : List (Term Entry) := [
  expr7412, (.div (.add expr7413 expr7413) (.nat 2)),
  (.div (.add expr7416 expr7416) (.nat 2)), (.div (.add expr7423 expr7423) (.nat 2)),
  (.div (.add expr7430 expr7430) (.nat 2)), expr7435,
  expr7435, (.div (.add expr7436 expr7436) (.nat 2)),
  (.div (.add expr7439 expr7439) (.nat 2)), (.div (.add expr7443 expr7443) (.nat 2)),
  (.div (.add (.sub expr7446 expr2421) (.sub expr7446 expr2423)) (.nat 2)), (.div (.add expr7452 expr7452) (.nat 2)),
  expr7456, expr7458,
  expr7460, expr7462,
  expr7464, expr7466,
  expr7468, expr7470,
  expr7472, expr7474,
  expr7476, expr7478]
def expr7480 : Term Entry := (.div (.add expr2387 expr2389) (.nat 2))
def expr7482 : Term Entry := (.div (.add expr2421 expr2423) (.nat 2))
def expr7484 : Term Entry := (.div (.add expr2427 expr2427) (.nat 2))
def expr7489 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) .one) (.mul .one (.pow (.atom entry416) 2))) (.nat 2))
def expr7493 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry416)) (.mul (.atom entry416) (.pow (.atom entry416) 2))) (.nat 2))
def expr7497 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1358)) (.mul (.atom entry1358) (.pow (.atom entry416) 2))) (.nat 2))
def expr7501 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1341)) (.mul (.atom entry1341) (.pow (.atom entry416) 2))) (.nat 2))
def expr7505 : Term Entry := (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1342)) (.mul (.atom entry1342) (.pow (.atom entry416) 2))) (.nat 2))
def expr7506 : Term Entry := (.mul (.pow (.atom entry416) 2) (.pow (.atom entry416) 2))
def expr7508 : Term Entry := (.div (.add expr7506 expr7506) (.nat 2))
def expr7512 : Term Entry := (.div (.add (.mul expr1943 .one) (.mul .one expr1943)) (.nat 2))
def expr7516 : Term Entry := (.div (.add (.mul expr1943 (.atom entry416)) (.mul (.atom entry416) expr1943)) (.nat 2))
def expr7520 : Term Entry := (.div (.add (.mul expr1943 (.atom entry1358)) (.mul (.atom entry1358) expr1943)) (.nat 2))
def expr7521 : Term Entry := (.mul expr1943 (.atom entry1341))
def expr7522 : Term Entry := (.mul (.atom entry1341) expr1943)
def expr7525 : Term Entry := (.mul expr1943 (.atom entry1342))
def expr7526 : Term Entry := (.mul (.atom entry1342) expr1943)
def expr7529 : Term Entry := (.mul expr1943 (.pow (.atom entry416) 2))
def expr7530 : Term Entry := (.mul (.pow (.atom entry416) 2) expr1943)
def expr7535 : Term Entry := (.div (.add (.mul expr1943 expr1943) (.mul expr1943 expr1943)) (.nat 2))
def expr7540 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) .one) (.mul .one (.pow (.atom entry1358) 2))) (.nat 2))
def expr7544 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry416)) (.mul (.atom entry416) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7548 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1358)) (.mul (.atom entry1358) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7552 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1341)) (.mul (.atom entry1341) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7556 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1342)) (.mul (.atom entry1342) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7560 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.pow (.atom entry1358) 2))) (.nat 2))
def expr7564 : Term Entry := (.div (.add (.mul (.pow (.atom entry1358) 2) expr1943) (.mul expr1943 (.pow (.atom entry1358) 2))) (.nat 2))
def expr7565 : Term Entry := (.mul (.pow (.atom entry1358) 2) (.pow (.atom entry1358) 2))
def expr7567 : Term Entry := (.div (.add expr7565 expr7565) (.nat 2))
def baseBlocks1960 : List (Term Entry) := [
  expr7480, expr7482,
  expr7484, expr7489,
  expr7493, expr7497,
  expr7501, expr7505,
  expr7508, expr7512,
  expr7516, expr7520,
  (.div (.add expr7521 expr7522) (.nat 2)), (.div (.add expr7525 expr7526) (.nat 2)),
  (.div (.add expr7529 expr7530) (.nat 2)), expr7535,
  expr7540, expr7544,
  expr7548, expr7552,
  expr7556, expr7560,
  expr7564, expr7567]
def baseBlocks1984 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry808) .one) (.mul .one (.atom entry808))) (.nat 2)), (.div (.add (.mul (.atom entry808) (.atom entry416)) (.mul (.atom entry416) (.atom entry808))) (.nat 2)),
  (.div (.add (.mul (.atom entry808) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry808))) (.nat 2)), (.div (.add (.mul (.atom entry808) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry808))) (.nat 2)),
  (.div (.add (.mul (.atom entry808) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry808))) (.nat 2)), (.div (.add (.mul (.atom entry808) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry808))) (.nat 2)),
  (.div (.add (.mul (.atom entry808) expr1943) (.mul expr1943 (.atom entry808))) (.nat 2)), (.div (.add (.mul (.atom entry808) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry808))) (.nat 2)),
  (.div (.add expr693 expr693) (.nat 2)), (.div (.add (.mul (.atom entry777) .one) (.mul .one (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.atom entry777) (.atom entry416)) (.mul (.atom entry416) (.atom entry777))) (.nat 2)), (.div (.add (.mul (.atom entry777) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.atom entry777) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry777))) (.nat 2)), (.div (.add (.mul (.atom entry777) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.atom entry777) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry777))) (.nat 2)), (.div (.add (.mul (.atom entry777) expr1943) (.mul expr1943 (.atom entry777))) (.nat 2)),
  (.div (.add (.mul (.atom entry777) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry777))) (.nat 2)), (.div (.add expr737 expr742) (.nat 2)),
  (.div (.add expr752 expr752) (.nat 2)), (.div (.add (.mul (.atom entry833) .one) (.mul .one (.atom entry833))) (.nat 2)),
  (.div (.add (.mul (.atom entry833) (.atom entry416)) (.mul (.atom entry416) (.atom entry833))) (.nat 2)), (.div (.add (.mul (.atom entry833) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry833))) (.nat 2)),
  (.div (.add (.mul (.atom entry833) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry833))) (.nat 2)), (.div (.add (.mul (.atom entry833) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry833))) (.nat 2))]
def expr7714 : Term Entry := (.sub (.atom entry416) (.arg (.name .eLo)))
def expr7717 : Term Entry := (.div (.add (.mul expr7714 (.mul .one .one)) (.mul expr7714 (.mul .one .one))) (.nat 2))
def expr7721 : Term Entry := (.div (.add (.mul expr7714 (.mul (.atom entry416) .one)) (.mul expr7714 (.mul .one (.atom entry416)))) (.nat 2))
def expr7724 : Term Entry := (.div (.add (.mul expr7714 expr1899) (.mul expr7714 expr1899)) (.nat 2))
def expr7728 : Term Entry := (.div (.add (.mul expr7714 (.mul (.atom entry1358) .one)) (.mul expr7714 (.mul .one (.atom entry1358)))) (.nat 2))
def expr7735 : Term Entry := (.div (.add (.mul expr7714 expr1947) (.mul expr7714 expr1947)) (.nat 2))
def baseBlocks2008 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry833) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry833))) (.nat 2)), (.div (.add (.mul (.atom entry833) expr1943) (.mul expr1943 (.atom entry833))) (.nat 2)),
  (.div (.add (.mul (.atom entry833) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry833))) (.nat 2)), (.div (.add expr1162 expr1167) (.nat 2)),
  (.div (.add expr1176 expr1181) (.nat 2)), (.div (.add expr1263 expr1263) (.nat 2)),
  (.div (.add (.mul (.atom entry1012) .one) (.mul .one (.atom entry1012))) (.nat 2)), (.div (.add (.mul (.atom entry1012) (.atom entry416)) (.mul (.atom entry416) (.atom entry1012))) (.nat 2)),
  (.div (.add (.mul (.atom entry1012) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry1012))) (.nat 2)), (.div (.add (.mul (.atom entry1012) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry1012))) (.nat 2)),
  (.div (.add (.mul (.atom entry1012) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry1012))) (.nat 2)), (.div (.add (.mul (.atom entry1012) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry1012))) (.nat 2)),
  (.div (.add (.mul (.atom entry1012) expr1943) (.mul expr1943 (.atom entry1012))) (.nat 2)), (.div (.add (.mul (.atom entry1012) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry1012))) (.nat 2)),
  (.div (.add expr1308 expr1313) (.nat 2)), (.div (.add expr1334 expr1339) (.nat 2)),
  (.div (.add expr1423 expr1428) (.nat 2)), (.div (.add expr1441 expr1441) (.nat 2)),
  expr7717, expr7721,
  expr7724, expr7728,
  (.div (.add (.mul expr7714 expr1941) (.mul expr7714 expr1943)) (.nat 2)), expr7735]
def expr7737 : Term Entry := (.sub (.arg (.name .eHi)) (.atom entry416))
def expr7740 : Term Entry := (.div (.add (.mul expr7737 (.mul .one .one)) (.mul expr7737 (.mul .one .one))) (.nat 2))
def expr7744 : Term Entry := (.div (.add (.mul expr7737 (.mul (.atom entry416) .one)) (.mul expr7737 (.mul .one (.atom entry416)))) (.nat 2))
def expr7747 : Term Entry := (.div (.add (.mul expr7737 expr1899) (.mul expr7737 expr1899)) (.nat 2))
def expr7751 : Term Entry := (.div (.add (.mul expr7737 (.mul (.atom entry1358) .one)) (.mul expr7737 (.mul .one (.atom entry1358)))) (.nat 2))
def expr7758 : Term Entry := (.div (.add (.mul expr7737 expr1947) (.mul expr7737 expr1947)) (.nat 2))
def expr7760 : Term Entry := (.mul (.mul expr7737 expr7714) (.mul .one .one))
def expr7767 : Term Entry := (.mul (.mul expr7737 expr7714) expr1899)
def expr7778 : Term Entry := (.mul (.mul expr7737 expr7714) expr1947)
def expr7782 : Term Entry := (.sub (.atom entry1358) (.arg (.name .vLo)))
def expr7785 : Term Entry := (.div (.add (.mul expr7782 (.mul .one .one)) (.mul expr7782 (.mul .one .one))) (.nat 2))
def expr7789 : Term Entry := (.div (.add (.mul expr7782 (.mul (.atom entry416) .one)) (.mul expr7782 (.mul .one (.atom entry416)))) (.nat 2))
def expr7792 : Term Entry := (.div (.add (.mul expr7782 expr1899) (.mul expr7782 expr1899)) (.nat 2))
def expr7796 : Term Entry := (.div (.add (.mul expr7782 (.mul (.atom entry1358) .one)) (.mul expr7782 (.mul .one (.atom entry1358)))) (.nat 2))
def expr7803 : Term Entry := (.div (.add (.mul expr7782 expr1947) (.mul expr7782 expr1947)) (.nat 2))
def expr7805 : Term Entry := (.sub (.arg (.name .vHi)) (.atom entry1358))
def expr7808 : Term Entry := (.div (.add (.mul expr7805 (.mul .one .one)) (.mul expr7805 (.mul .one .one))) (.nat 2))
def expr7812 : Term Entry := (.div (.add (.mul expr7805 (.mul (.atom entry416) .one)) (.mul expr7805 (.mul .one (.atom entry416)))) (.nat 2))
def expr7815 : Term Entry := (.div (.add (.mul expr7805 expr1899) (.mul expr7805 expr1899)) (.nat 2))
def expr7819 : Term Entry := (.div (.add (.mul expr7805 (.mul (.atom entry1358) .one)) (.mul expr7805 (.mul .one (.atom entry1358)))) (.nat 2))
def expr7826 : Term Entry := (.div (.add (.mul expr7805 expr1947) (.mul expr7805 expr1947)) (.nat 2))
def baseBlocks2032 : List (Term Entry) := [
  expr7740, expr7744,
  expr7747, expr7751,
  (.div (.add (.mul expr7737 expr1941) (.mul expr7737 expr1943)) (.nat 2)), expr7758,
  (.div (.add expr7760 expr7760) (.nat 2)), (.div (.add (.mul (.mul expr7737 expr7714) (.mul (.atom entry416) .one)) (.mul (.mul expr7737 expr7714) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add expr7767 expr7767) (.nat 2)), (.div (.add (.mul (.mul expr7737 expr7714) (.mul (.atom entry1358) .one)) (.mul (.mul expr7737 expr7714) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7737 expr7714) expr1941) (.mul (.mul expr7737 expr7714) expr1943)) (.nat 2)), (.div (.add expr7778 expr7778) (.nat 2)),
  expr7785, expr7789,
  expr7792, expr7796,
  (.div (.add (.mul expr7782 expr1941) (.mul expr7782 expr1943)) (.nat 2)), expr7803,
  expr7808, expr7812,
  expr7815, expr7819,
  (.div (.add (.mul expr7805 expr1941) (.mul expr7805 expr1943)) (.nat 2)), expr7826]
def expr7828 : Term Entry := (.mul (.mul expr7805 expr7782) (.mul .one .one))
def expr7835 : Term Entry := (.mul (.mul expr7805 expr7782) expr1899)
def expr7846 : Term Entry := (.mul (.mul expr7805 expr7782) expr1947)
def baseBlocks2056 : List (Term Entry) := [
  (.div (.add expr7828 expr7828) (.nat 2)), (.div (.add (.mul (.mul expr7805 expr7782) (.mul (.atom entry416) .one)) (.mul (.mul expr7805 expr7782) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add expr7835 expr7835) (.nat 2)), (.div (.add (.mul (.mul expr7805 expr7782) (.mul (.atom entry1358) .one)) (.mul (.mul expr7805 expr7782) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7805 expr7782) expr1941) (.mul (.mul expr7805 expr7782) expr1943)) (.nat 2)), (.div (.add expr7846 expr7846) (.nat 2))]
def baseBlocks : List (Term Entry) :=
  baseBlocks16 ++ baseBlocks40 ++ baseBlocks64 ++ baseBlocks88 ++ baseBlocks112 ++
  baseBlocks136 ++ baseBlocks160 ++ baseBlocks184 ++ baseBlocks208 ++ baseBlocks232 ++
  baseBlocks256 ++ baseBlocks280 ++ baseBlocks304 ++ baseBlocks328 ++ baseBlocks352 ++
  baseBlocks376 ++ baseBlocks400 ++ baseBlocks424 ++ baseBlocks448 ++ baseBlocks472 ++
  baseBlocks496 ++ baseBlocks520 ++ baseBlocks544 ++ baseBlocks568 ++ baseBlocks592 ++
  baseBlocks616 ++ baseBlocks640 ++ baseBlocks664 ++ baseBlocks688 ++ baseBlocks712 ++
  baseBlocks736 ++ baseBlocks760 ++ baseBlocks784 ++ baseBlocks808 ++ baseBlocks832 ++
  baseBlocks856 ++ baseBlocks880 ++ baseBlocks904 ++ baseBlocks928 ++ baseBlocks952 ++
  baseBlocks976 ++ baseBlocks1000 ++ baseBlocks1024 ++ baseBlocks1048 ++ baseBlocks1072 ++
  baseBlocks1096 ++ baseBlocks1120 ++ baseBlocks1144 ++ baseBlocks1168 ++ baseBlocks1192 ++
  baseBlocks1216 ++ baseBlocks1240 ++ baseBlocks1264 ++ baseBlocks1288 ++ baseBlocks1312 ++
  baseBlocks1336 ++ baseBlocks1360 ++ baseBlocks1384 ++ baseBlocks1408 ++ baseBlocks1432 ++
  baseBlocks1456 ++ baseBlocks1480 ++ baseBlocks1504 ++ baseBlocks1528 ++ baseBlocks1552 ++
  baseBlocks1576 ++ baseBlocks1600 ++ baseBlocks1624 ++ baseBlocks1648 ++ baseBlocks1672 ++
  baseBlocks1696 ++ baseBlocks1720 ++ baseBlocks1744 ++ baseBlocks1768 ++ baseBlocks1792 ++
  baseBlocks1816 ++ baseBlocks1840 ++ baseBlocks1864 ++ baseBlocks1888 ++ baseBlocks1912 ++
  baseBlocks1936 ++ baseBlocks1960 ++ baseBlocks1984 ++ baseBlocks2008 ++ baseBlocks2032 ++
  baseBlocks2056

#print axioms baseBlocks
end Erdos1020.Slice.Traces.Moments.Code
