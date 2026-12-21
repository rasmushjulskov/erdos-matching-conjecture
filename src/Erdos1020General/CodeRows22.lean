import Erdos1020General.CodeRows21

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr18124 : Term Entry := (.mul expr7851 (.mul expr7851 (.atom entry416)))
def expr18128 : Term Entry := (.mul (.atom entry1353) (.mul expr7851 (.atom entry416)))
def expr18143 : Term Entry := (.mul (.mul expr7851 (.atom entry416)) (.mul expr7851 (.atom entry416)))
def expr18151 : Term Entry := (.mul (.atom entry1353) expr1943)
def expr18169 : Term Entry := (.div (.add (.mul (.atom entry1341) expr7851) (.mul expr7851 (.atom entry1341))) (.nat 2))
def expr18173 : Term Entry := (.div (.add (.mul (.atom entry1341) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1341))) (.nat 2))
def expr18177 : Term Entry := (.div (.add (.mul (.atom entry1341) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1341))) (.nat 2))
def traceBlocks4536 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry416) expr9326) (.mul expr9326 (.atom entry416))) (.nat 2)), expr7460,
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) .one) (.mul .one (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry1358)) (.mul (.atom entry1358) (.mul expr7851 (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr7851) expr18124) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry1353)) expr18128) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr9326) (.mul expr9326 (.mul expr7851 (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry416)) (.mul (.atom entry416) (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add expr18143 expr18143) (.nat 2)),
  expr7512, expr7520,
  (.div (.add (.mul expr1943 expr7851) (.mul expr7851 expr1943)) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry1353)) expr18151) (.nat 2)),
  (.div (.add (.mul expr1943 (.pow expr7851 2)) (.mul (.pow expr7851 2) expr1943)) (.nat 2)), (.div (.add (.mul expr1943 expr9326) (.mul expr9326 expr1943)) (.nat 2)),
  expr7516, (.div (.add (.mul expr1943 (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) expr1943)) (.nat 2)),
  expr7535, expr7468,
  expr7472, expr18169,
  expr18173, expr18177]
def expr18191 : Term Entry := (.div (.add (.mul (.atom entry1354) .one) (.mul .one (.atom entry1354))) (.nat 2))
def expr18195 : Term Entry := (.div (.add (.mul (.atom entry1354) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry1354))) (.nat 2))
def expr18199 : Term Entry := (.div (.add (.mul (.atom entry1354) expr7851) (.mul expr7851 (.atom entry1354))) (.nat 2))
def expr18203 : Term Entry := (.div (.add (.mul (.atom entry1354) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1354))) (.nat 2))
def expr18207 : Term Entry := (.div (.add (.mul (.atom entry1354) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1354))) (.nat 2))
def expr18215 : Term Entry := (.div (.add (.mul (.atom entry1354) (.atom entry416)) (.mul (.atom entry416) (.atom entry1354))) (.nat 2))
def expr18224 : Term Entry := (.mul (.atom entry1354) (.atom entry1341))
def expr18225 : Term Entry := (.mul (.atom entry1341) (.atom entry1354))
def expr18228 : Term Entry := (.mul (.atom entry1354) (.atom entry1354))
def expr18230 : Term Entry := (.div (.add expr18228 expr18228) (.nat 2))
def traceBlocks4560 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry1341) expr9326) (.mul expr9326 (.atom entry1341))) (.nat 2)), expr7470,
  (.div (.add (.mul (.atom entry1341) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry1341))) (.nat 2)), (.div (.add expr7522 expr7521) (.nat 2)),
  expr7474, expr18191,
  expr18195, expr18199,
  expr18203, expr18207,
  (.div (.add (.mul (.atom entry1354) expr9326) (.mul expr9326 (.atom entry1354))) (.nat 2)), expr18215,
  (.div (.add (.mul (.atom entry1354) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry1354))) (.nat 2)), (.div (.add (.mul (.atom entry1354) expr1943) (.mul expr1943 (.atom entry1354))) (.nat 2)),
  (.div (.add expr18224 expr18225) (.nat 2)), expr18230,
  expr7476, expr7480,
  (.div (.add (.mul (.atom entry1342) expr7851) (.mul expr7851 (.atom entry1342))) (.nat 2)), (.div (.add (.mul (.atom entry1342) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1342))) (.nat 2)),
  (.div (.add (.mul (.atom entry1342) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1342))) (.nat 2)), (.div (.add (.mul (.atom entry1342) expr9326) (.mul expr9326 (.atom entry1342))) (.nat 2)),
  expr7478, (.div (.add (.mul (.atom entry1342) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry1342))) (.nat 2))]
def expr18305 : Term Entry := (.mul (.atom entry1355) (.atom entry1355))
def traceBlocks4584 : List (Term Entry) := [
  (.div (.add expr7526 expr7525) (.nat 2)), expr7482,
  (.div (.add (.mul (.atom entry1342) (.atom entry1354)) (.mul (.atom entry1354) (.atom entry1342))) (.nat 2)), expr7484,
  (.div (.add (.mul (.atom entry1355) .one) (.mul .one (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) expr7851) (.mul expr7851 (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) expr9326) (.mul expr9326 (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) (.atom entry416)) (.mul (.atom entry416) (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) expr1943) (.mul expr1943 (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.atom entry1341)) (.mul (.atom entry1341) (.atom entry1355))) (.nat 2)),
  (.div (.add (.mul (.atom entry1355) (.atom entry1354)) (.mul (.atom entry1354) (.atom entry1355))) (.nat 2)), (.div (.add (.mul (.atom entry1355) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry1355))) (.nat 2)),
  (.div (.add expr18305 expr18305) (.nat 2)), expr7489,
  expr7497, (.div (.add (.mul (.pow (.atom entry416) 2) expr7851) (.mul expr7851 (.pow (.atom entry416) 2))) (.nat 2)),
  (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1353)) (.mul (.atom entry1353) (.pow (.atom entry416) 2))) (.nat 2)), (.div (.add (.mul (.pow (.atom entry416) 2) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.pow (.atom entry416) 2))) (.nat 2)),
  (.div (.add (.mul (.pow (.atom entry416) 2) expr9326) (.mul expr9326 (.pow (.atom entry416) 2))) (.nat 2)), expr7493]
def expr18367 : Term Entry := (.div (.add (.mul (.atom entry1360) .one) (.mul .one (.atom entry1360))) (.nat 2))
def expr18369 : Term Entry := (.div (.add expr9401 expr9403) (.nat 2))
def traceBlocks4608 : List (Term Entry) := [
  (.div (.add (.mul (.pow (.atom entry416) 2) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.pow (.atom entry416) 2))) (.nat 2)), (.div (.add expr7530 expr7529) (.nat 2)),
  expr7501, (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1354)) (.mul (.atom entry1354) (.pow (.atom entry416) 2))) (.nat 2)),
  expr7505, (.div (.add (.mul (.pow (.atom entry416) 2) (.atom entry1355)) (.mul (.atom entry1355) (.pow (.atom entry416) 2))) (.nat 2)),
  expr7508, expr7540,
  expr7548, (.div (.add (.mul (.pow (.atom entry1358) 2) expr7851) (.mul expr7851 (.pow (.atom entry1358) 2))) (.nat 2)),
  (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1353)) (.mul (.atom entry1353) (.pow (.atom entry1358) 2))) (.nat 2)), (.div (.add (.mul (.pow (.atom entry1358) 2) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.pow (.atom entry1358) 2))) (.nat 2)),
  (.div (.add (.mul (.pow (.atom entry1358) 2) expr9326) (.mul expr9326 (.pow (.atom entry1358) 2))) (.nat 2)), expr7544,
  (.div (.add (.mul (.pow (.atom entry1358) 2) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7851 (.atom entry416)) (.pow (.atom entry1358) 2))) (.nat 2)), expr7564,
  expr7552, (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1354)) (.mul (.atom entry1354) (.pow (.atom entry1358) 2))) (.nat 2)),
  expr7556, (.div (.add (.mul (.pow (.atom entry1358) 2) (.atom entry1355)) (.mul (.atom entry1355) (.pow (.atom entry1358) 2))) (.nat 2)),
  expr7560, expr7567,
  expr18367, expr18369]
def expr18371 : Term Entry := (.div (.add expr9383 expr9385) (.nat 2))
def expr18373 : Term Entry := (.div (.add expr9407 expr9409) (.nat 2))
def expr18375 : Term Entry := (.div (.add expr9389 expr9391) (.nat 2))
def expr18376 : Term Entry := (.mul (.atom entry1360) expr9326)
def expr18381 : Term Entry := (.div (.add expr9395 expr9397) (.nat 2))
def expr18382 : Term Entry := (.mul (.atom entry1360) (.mul expr7851 (.atom entry416)))
def expr18386 : Term Entry := (.mul (.atom entry1360) expr1943)
def expr18390 : Term Entry := (.mul (.atom entry1360) (.atom entry1341))
def expr18391 : Term Entry := (.mul (.atom entry1341) (.atom entry1360))
def expr18394 : Term Entry := (.mul (.atom entry1360) (.atom entry1354))
def expr18395 : Term Entry := (.mul (.atom entry1354) (.atom entry1360))
def expr18415 : Term Entry := (.div (.add expr9413 expr9413) (.nat 2))
def expr18417 : Term Entry := (.div (.add (.mul (.atom entry1361) .one) (.mul .one (.atom entry1361))) (.nat 2))
def expr18419 : Term Entry := (.div (.add expr9441 expr9443) (.nat 2))
def expr18421 : Term Entry := (.div (.add expr9423 expr9425) (.nat 2))
def expr18423 : Term Entry := (.div (.add expr9447 expr9449) (.nat 2))
def expr18425 : Term Entry := (.div (.add expr9429 expr9431) (.nat 2))
def expr18426 : Term Entry := (.mul (.atom entry1361) expr9326)
def expr18431 : Term Entry := (.div (.add expr9435 expr9437) (.nat 2))
def expr18432 : Term Entry := (.mul (.atom entry1361) (.mul expr7851 (.atom entry416)))
def expr18436 : Term Entry := (.mul (.atom entry1361) expr1943)
def expr18440 : Term Entry := (.mul (.atom entry1361) (.atom entry1341))
def expr18441 : Term Entry := (.mul (.atom entry1341) (.atom entry1361))
def traceBlocks4632 : List (Term Entry) := [
  expr18371, expr18373,
  expr18375, (.div (.add expr18376 (.mul expr9326 (.atom entry1360))) (.nat 2)),
  expr18381, (.div (.add expr18382 (.mul (.mul expr7851 (.atom entry416)) (.atom entry1360))) (.nat 2)),
  (.div (.add expr18386 (.mul expr1943 (.atom entry1360))) (.nat 2)), (.div (.add expr18390 expr18391) (.nat 2)),
  (.div (.add expr18394 expr18395) (.nat 2)), (.div (.add (.mul (.atom entry1360) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry1360))) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) (.atom entry1355)) (.mul (.atom entry1355) (.atom entry1360))) (.nat 2)), (.div (.add (.mul (.atom entry1360) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry1360))) (.nat 2)),
  (.div (.add (.mul (.atom entry1360) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry1360))) (.nat 2)), expr18415,
  expr18417, expr18419,
  expr18421, expr18423,
  expr18425, (.div (.add expr18426 (.mul expr9326 (.atom entry1361))) (.nat 2)),
  expr18431, (.div (.add expr18432 (.mul (.mul expr7851 (.atom entry416)) (.atom entry1361))) (.nat 2)),
  (.div (.add expr18436 (.mul expr1943 (.atom entry1361))) (.nat 2)), (.div (.add expr18440 expr18441) (.nat 2))]
def expr18444 : Term Entry := (.mul (.atom entry1361) (.atom entry1354))
def expr18445 : Term Entry := (.mul (.atom entry1354) (.atom entry1361))
def expr18465 : Term Entry := (.div (.add expr9453 expr9455) (.nat 2))
def expr18467 : Term Entry := (.div (.add expr9459 expr9459) (.nat 2))
def traceBlocks4656 : List (Term Entry) := [
  (.div (.add expr18444 expr18445) (.nat 2)), (.div (.add (.mul (.atom entry1361) (.atom entry1342)) (.mul (.atom entry1342) (.atom entry1361))) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) (.atom entry1355)) (.mul (.atom entry1355) (.atom entry1361))) (.nat 2)), (.div (.add (.mul (.atom entry1361) (.pow (.atom entry416) 2)) (.mul (.pow (.atom entry416) 2) (.atom entry1361))) (.nat 2)),
  (.div (.add (.mul (.atom entry1361) (.pow (.atom entry1358) 2)) (.mul (.pow (.atom entry1358) 2) (.atom entry1361))) (.nat 2)), expr18465,
  expr18467, expr7456,
  expr7458, expr7460,
  expr7462, expr7464,
  expr7466, expr18057,
  (.div (.add (.mul expr7851 (.atom entry416)) (.mul (.atom entry416) expr7851)) (.nat 2)), expr18059,
  expr18061, expr18063,
  (.div (.add expr9361 expr9363) (.nat 2)), expr18065,
  expr18067, expr18069,
  expr18071, (.div (.add expr9313 expr9311) (.nat 2))]
def expr18505 : Term Entry := (.mul (.atom entry1359) (.atom entry416))
def expr18506 : Term Entry := (.mul (.atom entry416) (.atom entry1359))
def expr18509 : Term Entry := (.mul (.atom entry1359) (.atom entry1358))
def expr18510 : Term Entry := (.mul (.atom entry1358) (.atom entry1359))
def expr18513 : Term Entry := (.mul (.atom entry1359) expr7851)
def expr18514 : Term Entry := (.mul expr7851 (.atom entry1359))
def expr18529 : Term Entry := (.mul (.atom entry1359) (.atom entry1359))
def traceBlocks4680 : List (Term Entry) := [
  expr18073, expr18075,
  expr18077, expr18079,
  (.div (.add (.mul expr7891 .one) (.mul .one expr7891)) (.nat 2)), (.div (.add (.mul expr7891 (.atom entry416)) (.mul (.atom entry416) expr7891)) (.nat 2)),
  (.div (.add (.mul expr7891 (.atom entry1358)) (.mul (.atom entry1358) expr7891)) (.nat 2)), (.div (.add (.mul expr7891 expr7851) (.mul expr7851 expr7891)) (.nat 2)),
  (.div (.add (.mul expr7891 (.atom entry1353)) (.mul (.atom entry1353) expr7891)) (.nat 2)), (.div (.add (.mul expr7891 (.pow expr7851 2)) (.mul (.pow expr7851 2) expr7891)) (.nat 2)),
  (.div (.add (.mul expr7891 expr7891) (.mul expr7891 expr7891)) (.nat 2)), (.div (.add (.mul (.atom entry1359) .one) (.mul .one (.atom entry1359))) (.nat 2)),
  (.div (.add expr18505 expr18506) (.nat 2)), (.div (.add expr18509 expr18510) (.nat 2)),
  (.div (.add expr18513 expr18514) (.nat 2)), (.div (.add (.mul (.atom entry1359) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1359))) (.nat 2)),
  (.div (.add (.mul (.atom entry1359) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1359))) (.nat 2)), (.div (.add (.mul (.atom entry1359) expr7891) (.mul expr7891 (.atom entry1359))) (.nat 2)),
  (.div (.add expr18529 expr18529) (.nat 2)), expr18367,
  expr18381, expr18369,
  expr18371, expr18373]
def expr18536 : Term Entry := (.mul (.atom entry1360) (.atom entry1359))
def expr18537 : Term Entry := (.mul (.atom entry1359) (.atom entry1360))
def expr18544 : Term Entry := (.mul (.atom entry1361) (.atom entry1359))
def expr18545 : Term Entry := (.mul (.atom entry1359) (.atom entry1361))
def traceBlocks4704 : List (Term Entry) := [
  expr18375, (.div (.add (.mul (.atom entry1360) expr7891) (.mul expr7891 (.atom entry1360))) (.nat 2)),
  (.div (.add expr18536 expr18537) (.nat 2)), expr18415,
  expr18417, expr18431,
  expr18419, expr18421,
  expr18423, expr18425,
  (.div (.add (.mul (.atom entry1361) expr7891) (.mul expr7891 (.atom entry1361))) (.nat 2)), (.div (.add expr18544 expr18545) (.nat 2)),
  expr18465, expr18467,
  (.div (.add (.mul expr7929 .one) (.mul .one expr7929)) (.nat 2)), (.div (.add (.mul expr7929 (.atom entry416)) (.mul (.atom entry416) expr7929)) (.nat 2)),
  (.div (.add (.mul expr7929 (.atom entry1358)) (.mul (.atom entry1358) expr7929)) (.nat 2)), (.div (.add (.mul expr7929 expr7851) (.mul expr7851 expr7929)) (.nat 2)),
  (.div (.add (.mul expr7929 (.atom entry1353)) (.mul (.atom entry1353) expr7929)) (.nat 2)), (.div (.add (.mul expr7929 (.pow expr7851 2)) (.mul (.pow expr7851 2) expr7929)) (.nat 2)),
  (.div (.add (.mul expr7929 expr7891) (.mul expr7891 expr7929)) (.nat 2)), (.div (.add (.mul expr7929 (.atom entry1359)) (.mul (.atom entry1359) expr7929)) (.nat 2)),
  (.div (.add (.mul expr7929 (.atom entry1360)) (.mul (.atom entry1360) expr7929)) (.nat 2)), (.div (.add (.mul expr7929 (.atom entry1361)) (.mul (.atom entry1361) expr7929)) (.nat 2))]
def expr18635 : Term Entry := (.mul (.atom entry1348) (.atom entry1348))
def traceBlocks4728 : List (Term Entry) := [
  (.div (.add (.mul expr7929 expr7929) (.mul expr7929 expr7929)) (.nat 2)), (.div (.add (.mul (.atom entry1348) .one) (.mul .one (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) (.atom entry416)) (.mul (.atom entry416) (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) (.atom entry1358)) (.mul (.atom entry1358) (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) expr7851) (.mul expr7851 (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) (.atom entry1353)) (.mul (.atom entry1353) (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) (.pow expr7851 2)) (.mul (.pow expr7851 2) (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) expr7891) (.mul expr7891 (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) (.atom entry1359)) (.mul (.atom entry1359) (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) (.atom entry1360)) (.mul (.atom entry1360) (.atom entry1348))) (.nat 2)),
  (.div (.add (.mul (.atom entry1348) (.atom entry1361)) (.mul (.atom entry1361) (.atom entry1348))) (.nat 2)), (.div (.add (.mul (.atom entry1348) expr7929) (.mul expr7929 (.atom entry1348))) (.nat 2)),
  (.div (.add expr18635 expr18635) (.nat 2)), expr18191,
  expr18215, expr18195,
  expr18199, expr18203,
  expr18207, (.div (.add (.mul (.atom entry1354) expr7891) (.mul expr7891 (.atom entry1354))) (.nat 2)),
  (.div (.add (.mul (.atom entry1354) (.atom entry1359)) (.mul (.atom entry1359) (.atom entry1354))) (.nat 2)), (.div (.add expr18395 expr18394) (.nat 2)),
  (.div (.add expr18445 expr18444) (.nat 2)), (.div (.add (.mul (.atom entry1354) expr7929) (.mul expr7929 (.atom entry1354))) (.nat 2))]
def expr18687 : Term Entry := (.mul expr7851 (.mul expr7851 expr7851))
def traceBlocks4752 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry1354) (.atom entry1348)) (.mul (.atom entry1348) (.atom entry1354))) (.nat 2)), expr18230,
  expr7468, expr7470,
  expr7472, expr18169,
  expr18173, expr18177,
  (.div (.add (.mul (.atom entry1341) expr7891) (.mul expr7891 (.atom entry1341))) (.nat 2)), (.div (.add (.mul (.atom entry1341) (.atom entry1359)) (.mul (.atom entry1359) (.atom entry1341))) (.nat 2)),
  (.div (.add expr18391 expr18390) (.nat 2)), (.div (.add expr18441 expr18440) (.nat 2)),
  (.div (.add (.mul (.atom entry1341) expr7929) (.mul expr7929 (.atom entry1341))) (.nat 2)), (.div (.add (.mul (.atom entry1341) (.atom entry1348)) (.mul (.atom entry1348) (.atom entry1341))) (.nat 2)),
  (.div (.add expr18225 expr18224) (.nat 2)), expr7474,
  (.div (.add (.mul expr7851 (.mul .one .one)) (.mul expr7851 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7851 (.mul expr7851 .one)) (.mul expr7851 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18687 expr18687) (.nat 2)), (.div (.add (.mul expr7851 (.mul (.atom entry1358) .one)) (.mul expr7851 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7851 expr9324) (.mul expr7851 expr9326)) (.nat 2)), (.div (.add (.mul expr7851 expr1947) (.mul expr7851 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7851 (.mul (.atom entry1359) .one)) (.mul expr7851 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7851 expr18513) (.mul expr7851 expr18514)) (.nat 2))]
def expr18789 : Term Entry := (.mul expr7871 (.mul expr7851 expr7851))
def traceBlocks4776 : List (Term Entry) := [
  (.div (.add (.mul expr7851 expr18509) (.mul expr7851 expr18510)) (.nat 2)), (.div (.add (.mul expr7851 expr18529) (.mul expr7851 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7851 (.mul (.atom entry1360) .one)) (.mul expr7851 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7851 expr9383) (.mul expr7851 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7851 expr9401) (.mul expr7851 expr9403)) (.nat 2)), (.div (.add (.mul expr7851 expr18536) (.mul expr7851 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7851 expr9413) (.mul expr7851 expr9413)) (.nat 2)), (.div (.add (.mul expr7851 (.mul (.atom entry1361) .one)) (.mul expr7851 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7851 expr9423) (.mul expr7851 expr9425)) (.nat 2)), (.div (.add (.mul expr7851 expr9441) (.mul expr7851 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7851 expr18544) (.mul expr7851 expr18545)) (.nat 2)), (.div (.add (.mul expr7851 expr9453) (.mul expr7851 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7851 expr9459) (.mul expr7851 expr9459)) (.nat 2)), (.div (.add (.mul expr7851 (.mul (.atom entry416) .one)) (.mul expr7851 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7851 (.mul (.atom entry416) expr7851)) expr18124) (.nat 2)), (.div (.add (.mul expr7851 expr1943) (.mul expr7851 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7851 expr18506) (.mul expr7851 expr18505)) (.nat 2)), (.div (.add (.mul expr7851 expr9397) (.mul expr7851 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7851 expr9437) (.mul expr7851 expr9435)) (.nat 2)), (.div (.add (.mul expr7851 expr1899) (.mul expr7851 expr1899)) (.nat 2)),
  (.div (.add (.mul expr7871 (.mul .one .one)) (.mul expr7871 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7871 (.mul expr7851 .one)) (.mul expr7871 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18789 expr18789) (.nat 2)), (.div (.add (.mul expr7871 (.mul (.atom entry1358) .one)) (.mul expr7871 (.mul .one (.atom entry1358)))) (.nat 2))]
def traceBlocks4800 : List (Term Entry) := [
  (.div (.add (.mul expr7871 expr9324) (.mul expr7871 expr9326)) (.nat 2)), (.div (.add (.mul expr7871 expr1947) (.mul expr7871 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7871 (.mul (.atom entry1359) .one)) (.mul expr7871 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7871 expr18513) (.mul expr7871 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7871 expr18509) (.mul expr7871 expr18510)) (.nat 2)), (.div (.add (.mul expr7871 expr18529) (.mul expr7871 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7871 (.mul (.atom entry1360) .one)) (.mul expr7871 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7871 expr9383) (.mul expr7871 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7871 expr9401) (.mul expr7871 expr9403)) (.nat 2)), (.div (.add (.mul expr7871 expr18536) (.mul expr7871 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7871 expr9413) (.mul expr7871 expr9413)) (.nat 2)), (.div (.add (.mul expr7871 (.mul (.atom entry1361) .one)) (.mul expr7871 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7871 expr9423) (.mul expr7871 expr9425)) (.nat 2)), (.div (.add (.mul expr7871 expr9441) (.mul expr7871 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7871 expr18544) (.mul expr7871 expr18545)) (.nat 2)), (.div (.add (.mul expr7871 expr9453) (.mul expr7871 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7871 expr9459) (.mul expr7871 expr9459)) (.nat 2)), (.div (.add (.mul expr7871 (.mul (.atom entry416) .one)) (.mul expr7871 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7871 (.mul (.atom entry416) expr7851)) (.mul expr7871 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7871 expr1943) (.mul expr7871 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7871 expr18506) (.mul expr7871 expr18505)) (.nat 2)), (.div (.add (.mul expr7871 expr9397) (.mul expr7871 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7871 expr9437) (.mul expr7871 expr9435)) (.nat 2)), (.div (.add (.mul expr7871 expr1899) (.mul expr7871 expr1899)) (.nat 2))]
def expr18894 : Term Entry := (.mul expr7861 (.mul expr7851 expr7851))
def traceBlocks4824 : List (Term Entry) := [
  (.div (.add (.mul expr7861 (.mul .one .one)) (.mul expr7861 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7861 (.mul expr7851 .one)) (.mul expr7861 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18894 expr18894) (.nat 2)), (.div (.add (.mul expr7861 (.mul (.atom entry1358) .one)) (.mul expr7861 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7861 expr9324) (.mul expr7861 expr9326)) (.nat 2)), (.div (.add (.mul expr7861 expr1947) (.mul expr7861 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7861 (.mul (.atom entry1359) .one)) (.mul expr7861 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7861 expr18513) (.mul expr7861 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7861 expr18509) (.mul expr7861 expr18510)) (.nat 2)), (.div (.add (.mul expr7861 expr18529) (.mul expr7861 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7861 (.mul (.atom entry1360) .one)) (.mul expr7861 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7861 expr9383) (.mul expr7861 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7861 expr9401) (.mul expr7861 expr9403)) (.nat 2)), (.div (.add (.mul expr7861 expr18536) (.mul expr7861 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7861 expr9413) (.mul expr7861 expr9413)) (.nat 2)), (.div (.add (.mul expr7861 (.mul (.atom entry1361) .one)) (.mul expr7861 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7861 expr9423) (.mul expr7861 expr9425)) (.nat 2)), (.div (.add (.mul expr7861 expr9441) (.mul expr7861 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7861 expr18544) (.mul expr7861 expr18545)) (.nat 2)), (.div (.add (.mul expr7861 expr9453) (.mul expr7861 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7861 expr9459) (.mul expr7861 expr9459)) (.nat 2)), (.div (.add (.mul expr7861 (.mul (.atom entry416) .one)) (.mul expr7861 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7861 (.mul (.atom entry416) expr7851)) (.mul expr7861 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7861 expr1943) (.mul expr7861 expr1941)) (.nat 2))]

#print axioms traceBlocks4824
end Erdos1020.Slice.Traces.Moments.Code
