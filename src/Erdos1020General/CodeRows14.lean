import Erdos1020General.CodeRows13

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr10151 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry378)) (.mul (.mul expr7851 .one) (.atom entry378))) (.nat 2))
def expr10153 : Term Entry := (.mul (.mul .one .one) (.atom entry379))
def expr10157 : Term Entry := (.mul (.mul .one .one) (.atom entry377))
def expr10159 : Term Entry := (.div (.add expr10157 expr10157) (.nat 2))
def expr10161 : Term Entry := (.mul (.mul .one .one) (.atom entry395))
def expr10165 : Term Entry := (.mul (.mul .one .one) (.atom entry376))
def traceBlocks2616 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry384)) (.mul (.mul (.atom entry1358) .one) (.atom entry384))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry384)) (.mul (.mul (.atom entry1353) .one) (.atom entry384))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry384)) (.mul (.mul (.atom entry1360) .one) (.atom entry384))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry384)) (.mul (.mul (.atom entry1361) .one) (.atom entry384))) (.nat 2)),
  (.div (.add expr10096 expr10096) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry382)) (.mul (.mul expr7851 .one) (.atom entry382))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry383)) (.mul (.mul .one .one) (.atom entry387))) (.nat 2)), (.div (.add expr10110 expr10110) (.nat 2)),
  expr10115, (.div (.add expr10116 expr10117) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry380)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry380))) (.nat 2)), (.div (.add expr10124 expr10125) (.nat 2)),
  (.div (.add expr10128 expr10129) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry380)) (.mul (.mul (.atom entry1353) .one) (.atom entry380))) (.nat 2)),
  (.div (.add expr10136 expr10137) (.nat 2)), (.div (.add expr10140 expr10141) (.nat 2)),
  expr10147, expr10151,
  (.div (.add expr10153 expr10153) (.nat 2)), expr10159,
  (.div (.add expr10161 expr10161) (.nat 2)), (.div (.add expr10165 expr10165) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry376)) (.mul (.mul expr7851 .one) (.atom entry376))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry376)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry376))) (.nat 2))]
def expr10197 : Term Entry := (.mul (.mul .one .one) (.atom entry374))
def expr10205 : Term Entry := (.mul (.mul .one .one) (.atom entry375))
def expr10209 : Term Entry := (.mul (.mul .one .one) (.atom entry373))
def expr10219 : Term Entry := (.mul (.mul .one .one) (.atom entry392))
def expr10223 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry406))
def expr10224 : Term Entry := (.mul (.mul .one expr7851) (.atom entry406))
def expr10227 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry406))
def expr10255 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry403))
def expr10256 : Term Entry := (.mul (.mul .one expr7851) (.atom entry403))
def expr10259 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry403))
def expr10268 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry401))
def expr10269 : Term Entry := (.mul (.mul .one expr7851) (.atom entry401))
def expr10273 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry399))
def expr10274 : Term Entry := (.mul (.mul .one expr7851) (.atom entry399))
def traceBlocks2640 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry376)) (.mul (.mul (.atom entry416) .one) (.atom entry376))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry376)) (.mul (.mul (.atom entry1358) .one) (.atom entry376))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry376)) (.mul (.mul (.atom entry1353) .one) (.atom entry376))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry376)) (.mul (.mul (.atom entry1360) .one) (.atom entry376))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry376)) (.mul (.mul (.atom entry1361) .one) (.atom entry376))) (.nat 2)), (.div (.add expr10197 expr10197) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry374)) (.mul (.mul expr7851 .one) (.atom entry374))) (.nat 2)), (.div (.add expr10205 expr10205) (.nat 2)),
  (.div (.add expr10209 expr10209) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry393)) (.mul (.mul .one .one) (.atom entry394))) (.nat 2)),
  (.div (.add expr10219 expr10219) (.nat 2)), (.div (.add expr10223 expr10224) (.nat 2)),
  (.div (.add expr10227 expr10227) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry406)) (.mul expr9291 (.atom entry406))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry406)) (.mul (.mul (.atom entry416) expr7851) (.atom entry406))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry406)) (.mul expr9324 (.atom entry406))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry406)) (.mul expr9349 (.atom entry406))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry406)) (.mul expr9383 (.atom entry406))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry406)) (.mul expr9423 (.atom entry406))) (.nat 2)), (.div (.add expr10255 expr10256) (.nat 2)),
  (.div (.add expr10259 expr10259) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry405)) (.mul (.mul .one expr7851) (.atom entry405))) (.nat 2)),
  (.div (.add expr10268 expr10269) (.nat 2)), (.div (.add expr10273 expr10274) (.nat 2))]
def expr10283 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry412))
def expr10286 : Term Entry := (.mul (.mul .one .one) (.atom entry406))
def expr10315 : Term Entry := (.mul (.mul .one .one) (.atom entry403))
def expr10317 : Term Entry := (.div (.add expr10315 expr10315) (.nat 2))
def expr10319 : Term Entry := (.div (.add expr10256 expr10255) (.nat 2))
def expr10320 : Term Entry := (.mul (.mul .one .one) (.atom entry405))
def expr10323 : Term Entry := (.mul (.mul .one .one) (.atom entry401))
def expr10325 : Term Entry := (.div (.add expr10323 expr10323) (.nat 2))
def expr10326 : Term Entry := (.mul (.mul .one .one) (.atom entry399))
def expr10328 : Term Entry := (.div (.add expr10326 expr10326) (.nat 2))
def expr10329 : Term Entry := (.mul (.mul .one .one) (.atom entry397))
def expr10335 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry412)) (.mul (.mul expr7851 .one) (.atom entry412))) (.nat 2))
def expr10336 : Term Entry := (.mul (.mul .one .one) (.atom entry412))
def expr10338 : Term Entry := (.div (.add expr10336 expr10336) (.nat 2))
def traceBlocks2664 : List (Term Entry) := [
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry397)) (.mul (.mul .one expr7851) (.atom entry397))) (.nat 2)), (.div (.add expr10283 expr10283) (.nat 2)),
  (.div (.add expr10286 expr10286) (.nat 2)), (.div (.add expr10224 expr10223) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry406)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry406))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry406)) (.mul (.mul (.atom entry416) .one) (.atom entry406))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry406)) (.mul (.mul (.atom entry1358) .one) (.atom entry406))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry406)) (.mul (.mul (.atom entry1353) .one) (.atom entry406))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry406)) (.mul (.mul (.atom entry1360) .one) (.atom entry406))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry406)) (.mul (.mul (.atom entry1361) .one) (.atom entry406))) (.nat 2)),
  expr10317, expr10319,
  (.div (.add expr10320 expr10320) (.nat 2)), expr10325,
  expr10328, (.div (.add expr10329 expr10329) (.nat 2)),
  expr10335, expr10338,
  expr10338, expr10335,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry412)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry412))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry412)) (.mul (.mul (.atom entry416) .one) (.atom entry412))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry412)) (.mul (.mul (.atom entry1358) .one) (.atom entry412))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry412)) (.mul (.mul (.atom entry1353) .one) (.atom entry412))) (.nat 2))]
def expr10364 : Term Entry := (.mul (.mul .one .one) (.atom entry410))
def expr10366 : Term Entry := (.div (.add expr10364 expr10364) (.nat 2))
def expr10370 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry410)) (.mul (.mul expr7851 .one) (.atom entry410))) (.nat 2))
def expr10372 : Term Entry := (.mul (.mul .one .one) (.atom entry411))
def expr10376 : Term Entry := (.mul (.mul .one .one) (.atom entry409))
def expr10378 : Term Entry := (.div (.add expr10376 expr10376) (.nat 2))
def expr10380 : Term Entry := (.mul (.mul .one .one) (.atom entry408))
def expr10382 : Term Entry := (.div (.add expr10380 expr10380) (.nat 2))
def expr10384 : Term Entry := (.mul (.mul .one .one) (.atom entry407))
def expr10392 : Term Entry := (.mul (.mul .one .one) (.atom entry414))
def expr10396 : Term Entry := (.mul (.mul .one .one) (.atom entry415))
def expr10432 : Term Entry := (.mul (.mul .one .one) (.atom entry400))
def expr10436 : Term Entry := (.mul (.mul .one .one) (.atom entry398))
def expr10438 : Term Entry := (.div (.add expr10436 expr10436) (.nat 2))
def traceBlocks2688 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry412)) (.mul (.mul (.atom entry1360) .one) (.atom entry412))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry412)) (.mul (.mul (.atom entry1361) .one) (.atom entry412))) (.nat 2)),
  expr10366, expr10370,
  (.div (.add expr10372 expr10372) (.nat 2)), expr10378,
  expr10382, (.div (.add expr10384 expr10384) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry414)) (.mul (.mul expr7851 .one) (.atom entry414))) (.nat 2)), (.div (.add expr10392 expr10392) (.nat 2)),
  (.div (.add expr10396 expr10396) (.nat 2)), expr10317,
  expr10319, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry403)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry403))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry403)) (.mul (.mul (.atom entry416) .one) (.atom entry403))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry403)) (.mul (.mul (.atom entry1358) .one) (.atom entry403))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry403)) (.mul (.mul (.atom entry1353) .one) (.atom entry403))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry403)) (.mul (.mul (.atom entry1360) .one) (.atom entry403))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry403)) (.mul (.mul (.atom entry1361) .one) (.atom entry403))) (.nat 2)), expr10325,
  (.div (.add expr10269 expr10268) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry402)) (.mul (.mul .one .one) (.atom entry404))) (.nat 2)),
  (.div (.add expr10432 expr10432) (.nat 2)), expr10438]
def expr10440 : Term Entry := (.mul (.mul .one .one) (.atom entry396))
def expr10444 : Term Entry := (.mul (.mul .one .one) (.atom entry413))
def expr10449 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry380))
def traceBlocks2712 : List (Term Entry) := [
  (.div (.add expr10440 expr10440) (.nat 2)), expr10370,
  expr10366, (.div (.add expr10444 expr10444) (.nat 2)),
  expr10378, expr10115,
  (.div (.add expr10117 expr10116) (.nat 2)), (.div (.add expr10449 expr10449) (.nat 2)),
  (.div (.add expr10125 expr10124) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry380)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry380))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry380)) (.mul expr1899 (.atom entry380))) (.nat 2)), (.div (.add expr10129 expr10128) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry380)) (.mul expr9326 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry380)) (.mul expr1943 (.atom entry380))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry380)) (.mul expr1947 (.atom entry380))) (.nat 2)), (.div (.add expr10137 expr10136) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry380)) (.mul expr9385 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry380)) (.mul expr9397 (.atom entry380))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry380)) (.mul expr9403 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry380)) (.mul expr9413 (.atom entry380))) (.nat 2)),
  (.div (.add expr10141 expr10140) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry380)) (.mul expr9425 (.atom entry380))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry380)) (.mul expr9437 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry380)) (.mul expr9443 (.atom entry380))) (.nat 2))]
def expr10549 : Term Entry := (.sub (.sub (.atom entry1286) (.mul (.arg (.name .D)) (.atom entry368))) (.mul (.arg (.name .E)) (.atom entry391)))
def expr10550 : Term Entry := (.mul (.mul .one .one) expr10549)
def expr10557 : Term Entry := (.mul (.mul expr7851 expr7851) expr10549)
def traceBlocks2736 : List (Term Entry) := [
  (.div (.add (.mul expr9453 (.atom entry380)) (.mul expr9455 (.atom entry380))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry380)) (.mul expr9459 (.atom entry380))) (.nat 2)),
  expr10147, expr10151,
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry378)) (.mul (.mul (.atom entry416) .one) (.atom entry378))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry378)) (.mul (.mul (.atom entry1358) .one) (.atom entry378))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry378)) (.mul (.mul (.atom entry1360) .one) (.atom entry378))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry378)) (.mul (.mul (.atom entry1361) .one) (.atom entry378))) (.nat 2)),
  expr10159, expr10328,
  (.div (.add expr10274 expr10273) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry399)) (.mul (.mul (.atom entry416) .one) (.atom entry399))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry399)) (.mul (.mul (.atom entry1358) .one) (.atom entry399))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry399)) (.mul (.mul (.atom entry1360) .one) (.atom entry399))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry399)) (.mul (.mul (.atom entry1361) .one) (.atom entry399))) (.nat 2)), expr10438,
  expr10382, (.div (.add expr10550 expr10550) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) expr10549) (.mul (.mul .one expr7851) expr10549)) (.nat 2)), (.div (.add expr10557 expr10557) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr10549) (.mul (.mul .one (.pow expr7851 2)) expr10549)) (.nat 2)), (.div (.add (.mul expr9291 expr10549) (.mul expr9293 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9297 expr10549) (.mul expr9297 expr10549)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) expr10549) (.mul (.mul .one (.atom entry416)) expr10549)) (.nat 2))]
def traceBlocks2760 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry416) expr7851) expr10549) (.mul (.mul expr7851 (.atom entry416)) expr10549)) (.nat 2)), (.div (.add (.mul expr9311 expr10549) (.mul expr9313 expr10549)) (.nat 2)),
  (.div (.add (.mul expr1899 expr10549) (.mul expr1899 expr10549)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) expr10549) (.mul (.mul .one (.atom entry1358)) expr10549)) (.nat 2)),
  (.div (.add (.mul expr9324 expr10549) (.mul expr9326 expr10549)) (.nat 2)), (.div (.add (.mul expr9330 expr10549) (.mul expr9332 expr10549)) (.nat 2)),
  (.div (.add (.mul expr1941 expr10549) (.mul expr1943 expr10549)) (.nat 2)), (.div (.add (.mul expr1947 expr10549) (.mul expr1947 expr10549)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) expr10549) (.mul (.mul .one (.atom entry1353)) expr10549)) (.nat 2)), (.div (.add (.mul expr9349 expr10549) (.mul expr9351 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9355 expr10549) (.mul expr9357 expr10549)) (.nat 2)), (.div (.add (.mul expr9361 expr10549) (.mul expr9363 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9367 expr10549) (.mul expr9369 expr10549)) (.nat 2)), (.div (.add (.mul expr9373 expr10549) (.mul expr9373 expr10549)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) expr10549) (.mul (.mul .one (.atom entry1360)) expr10549)) (.nat 2)), (.div (.add (.mul expr9383 expr10549) (.mul expr9385 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9389 expr10549) (.mul expr9391 expr10549)) (.nat 2)), (.div (.add (.mul expr9395 expr10549) (.mul expr9397 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9401 expr10549) (.mul expr9403 expr10549)) (.nat 2)), (.div (.add (.mul expr9407 expr10549) (.mul expr9409 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9413 expr10549) (.mul expr9413 expr10549)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) expr10549) (.mul (.mul .one (.atom entry1361)) expr10549)) (.nat 2)),
  (.div (.add (.mul expr9423 expr10549) (.mul expr9425 expr10549)) (.nat 2)), (.div (.add (.mul expr9429 expr10549) (.mul expr9431 expr10549)) (.nat 2))]
def expr10689 : Term Entry := (.sub (.sub (.atom entry1239) (.mul (.arg (.name .D)) (.atom entry363))) (.mul (.arg (.name .E)) (.atom entry386)))
def expr10690 : Term Entry := (.mul (.mul .one .one) expr10689)
def expr10693 : Term Entry := (.mul (.mul .one expr7851) expr10689)
def expr10694 : Term Entry := (.mul (.mul expr7851 .one) expr10689)
def expr10724 : Term Entry := (.sub (.sub (.atom entry1213) (.mul (.arg (.name .D)) (.atom entry361))) (.mul (.arg (.name .E)) (.atom entry384)))
def expr10725 : Term Entry := (.mul (.mul .one .one) expr10724)
def expr10727 : Term Entry := (.div (.add expr10725 expr10725) (.nat 2))
def expr10730 : Term Entry := (.mul (.mul expr7851 expr7851) expr10689)
def expr10757 : Term Entry := (.mul (.mul expr7851 .one) expr10724)
def expr10758 : Term Entry := (.mul (.mul .one expr7851) expr10724)
def expr10761 : Term Entry := (.mul (.mul expr7851 expr7851) expr10724)
def traceBlocks2784 : List (Term Entry) := [
  (.div (.add (.mul expr9435 expr10549) (.mul expr9437 expr10549)) (.nat 2)), (.div (.add (.mul expr9441 expr10549) (.mul expr9443 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9447 expr10549) (.mul expr9449 expr10549)) (.nat 2)), (.div (.add (.mul expr9453 expr10549) (.mul expr9455 expr10549)) (.nat 2)),
  (.div (.add (.mul expr9459 expr10549) (.mul expr9459 expr10549)) (.nat 2)), (.div (.add expr10690 expr10690) (.nat 2)),
  (.div (.add expr10693 expr10694) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr10689) (.mul (.mul (.pow expr7851 2) .one) expr10689)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr10689) (.mul (.mul (.atom entry416) .one) expr10689)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr10689) (.mul (.mul (.atom entry1358) .one) expr10689)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr10689) (.mul (.mul (.atom entry1353) .one) expr10689)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr10689) (.mul (.mul (.atom entry1360) .one) expr10689)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr10689) (.mul (.mul (.atom entry1361) .one) expr10689)) (.nat 2)), expr10727,
  (.div (.add expr10694 expr10693) (.nat 2)), (.div (.add expr10730 expr10730) (.nat 2)),
  (.div (.add (.mul expr9293 expr10689) (.mul expr9291 expr10689)) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr10689) (.mul (.mul (.atom entry416) expr7851) expr10689)) (.nat 2)),
  (.div (.add (.mul expr9326 expr10689) (.mul expr9324 expr10689)) (.nat 2)), (.div (.add (.mul expr9351 expr10689) (.mul expr9349 expr10689)) (.nat 2)),
  (.div (.add (.mul expr9385 expr10689) (.mul expr9383 expr10689)) (.nat 2)), (.div (.add (.mul expr9425 expr10689) (.mul expr9423 expr10689)) (.nat 2)),
  (.div (.add expr10757 expr10758) (.nat 2)), (.div (.add expr10761 expr10761) (.nat 2))]
def expr10767 : Term Entry := (.sub (.sub (.atom entry1261) (.mul (.arg (.name .D)) (.atom entry367))) (.mul (.arg (.name .E)) (.atom entry390)))
def expr10768 : Term Entry := (.mul (.mul .one .one) expr10767)
def expr10802 : Term Entry := (.sub (.sub (.atom entry1246) (.mul (.arg (.name .D)) (.atom entry365))) (.mul (.arg (.name .E)) (.atom entry388)))
def expr10807 : Term Entry := (.sub (.sub (.atom entry1225) (.mul (.arg (.name .D)) (.atom entry362))) (.mul (.arg (.name .E)) (.atom entry385)))
def expr10819 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1258) (.mul (.arg (.name .D)) (.atom entry366))) (.mul (.arg (.name .E)) (.atom entry389))))
def expr10851 : Term Entry := (.sub (.sub (.atom entry1198) (.mul (.arg (.name .D)) (.atom entry359))) (.mul (.arg (.name .E)) (.atom entry382)))
def expr10852 : Term Entry := (.mul (.mul .one .one) expr10851)
def expr10875 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1193) (.mul (.arg (.name .D)) (.atom entry358))) (.mul (.arg (.name .E)) (.atom entry381))))
def traceBlocks2808 : List (Term Entry) := [
  (.div (.add expr10768 expr10768) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr10767) (.mul (.mul expr7851 .one) expr10767)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr10767) (.mul (.mul (.pow expr7851 2) .one) expr10767)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr10767) (.mul (.mul (.atom entry416) .one) expr10767)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr10767) (.mul (.mul (.atom entry1358) .one) expr10767)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr10767) (.mul (.mul (.atom entry1353) .one) expr10767)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr10767) (.mul (.mul (.atom entry1360) .one) expr10767)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr10767) (.mul (.mul (.atom entry1361) .one) expr10767)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr10802) (.mul (.mul .one .one) expr10807)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr10802) (.mul (.mul expr7851 .one) expr10807)) (.nat 2)),
  (.div (.add expr10819 expr10819) (.nat 2)), expr10727,
  (.div (.add expr10758 expr10757) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr10724) (.mul (.mul (.pow expr7851 2) .one) expr10724)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr10724) (.mul (.mul (.atom entry416) .one) expr10724)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr10724) (.mul (.mul (.atom entry1358) .one) expr10724)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr10724) (.mul (.mul (.atom entry1353) .one) expr10724)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr10724) (.mul (.mul (.atom entry1360) .one) expr10724)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr10724) (.mul (.mul (.atom entry1361) .one) expr10724)) (.nat 2)), (.div (.add expr10852 expr10852) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr10851) (.mul (.mul expr7851 .one) expr10851)) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1210) (.mul (.arg (.name .D)) (.atom entry360))) (.mul (.arg (.name .E)) (.atom entry383)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1243) (.mul (.arg (.name .D)) (.atom entry364))) (.mul (.arg (.name .E)) (.atom entry387))))) (.nat 2)),
  (.div (.add expr10875 expr10875) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr8484) (.mul (.mul .one .one) expr8484)) (.nat 2))]
def expr10911 : Term Entry := (.sub (.sub (.atom entry1174) (.mul (.arg (.name .D)) (.atom entry355))) (.mul (.arg (.name .E)) (.atom entry378)))
def expr10912 : Term Entry := (.mul (.mul .one .one) expr10911)
def expr10923 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1178) (.mul (.arg (.name .D)) (.atom entry356))) (.mul (.arg (.name .E)) (.atom entry379))))
def expr10930 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1171) (.mul (.arg (.name .D)) (.atom entry354))) (.mul (.arg (.name .E)) (.atom entry377))))
def expr10937 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1290) (.mul (.arg (.name .D)) (.atom entry372))) (.mul (.arg (.name .E)) (.atom entry395))))
def expr10943 : Term Entry := (.sub (.sub (.atom entry1167) (.mul (.arg (.name .D)) (.atom entry353))) (.mul (.arg (.name .E)) (.atom entry376)))
def expr10944 : Term Entry := (.mul (.mul .one .one) expr10943)
def expr10978 : Term Entry := (.sub (.sub (.atom entry1160) (.mul (.arg (.name .D)) (.atom entry351))) (.mul (.arg (.name .E)) (.atom entry374)))
def expr10979 : Term Entry := (.mul (.mul .one .one) expr10978)
def expr10990 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1164) (.mul (.arg (.name .D)) (.atom entry352))) (.mul (.arg (.name .E)) (.atom entry375))))
def expr10997 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1157) (.mul (.arg (.name .D)) (.atom entry350))) (.mul (.arg (.name .E)) (.atom entry373))))
def traceBlocks2832 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one expr7851) expr8484) (.mul (.mul expr7851 .one) expr8484)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr8484) (.mul (.mul (.pow expr7851 2) .one) expr8484)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr8484) (.mul (.mul (.atom entry416) .one) expr8484)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr8484) (.mul (.mul (.atom entry1358) .one) expr8484)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr8484) (.mul (.mul (.atom entry1353) .one) expr8484)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr8484) (.mul (.mul (.atom entry1360) .one) expr8484)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr8484) (.mul (.mul (.atom entry1361) .one) expr8484)) (.nat 2)), (.div (.add expr10912 expr10912) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr10911) (.mul (.mul expr7851 .one) expr10911)) (.nat 2)), (.div (.add expr10923 expr10923) (.nat 2)),
  (.div (.add expr10930 expr10930) (.nat 2)), (.div (.add expr10937 expr10937) (.nat 2)),
  (.div (.add expr10944 expr10944) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr10943) (.mul (.mul expr7851 .one) expr10943)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr10943) (.mul (.mul (.pow expr7851 2) .one) expr10943)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr10943) (.mul (.mul (.atom entry416) .one) expr10943)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr10943) (.mul (.mul (.atom entry1358) .one) expr10943)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr10943) (.mul (.mul (.atom entry1353) .one) expr10943)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr10943) (.mul (.mul (.atom entry1360) .one) expr10943)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr10943) (.mul (.mul (.atom entry1361) .one) expr10943)) (.nat 2)),
  (.div (.add expr10979 expr10979) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr10978) (.mul (.mul expr7851 .one) expr10978)) (.nat 2)),
  (.div (.add expr10990 expr10990) (.nat 2)), (.div (.add expr10997 expr10997) (.nat 2))]
def expr11016 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1287) (.mul (.arg (.name .D)) (.atom entry369))) (.mul (.arg (.name .E)) (.atom entry392))))
def expr11020 : Term Entry := (.mul (.mul .one .one) (.atom entry302))
def expr11027 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry302))
def traceBlocks2856 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1288) (.mul (.arg (.name .D)) (.atom entry370))) (.mul (.arg (.name .E)) (.atom entry393)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1289) (.mul (.arg (.name .D)) (.atom entry371))) (.mul (.arg (.name .E)) (.atom entry394))))) (.nat 2)), (.div (.add expr11016 expr11016) (.nat 2)),
  (.div (.add expr11020 expr11020) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry302)) (.mul (.mul .one expr7851) (.atom entry302))) (.nat 2)),
  (.div (.add expr11027 expr11027) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry302)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry302)) (.mul expr9293 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry302)) (.mul expr9297 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry302)) (.mul (.mul .one (.atom entry416)) (.atom entry302))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry302)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry302)) (.mul expr9313 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry302)) (.mul expr1899 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry302)) (.mul (.mul .one (.atom entry1358)) (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry302)) (.mul expr9326 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9330 (.atom entry302)) (.mul expr9332 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry302)) (.mul expr1943 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry302)) (.mul expr1947 (.atom entry302))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry302)) (.mul (.mul .one (.atom entry1353)) (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry302)) (.mul expr9351 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry302)) (.mul expr9357 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry302)) (.mul expr9363 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry302)) (.mul expr9369 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry302)) (.mul expr9373 (.atom entry302))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry302)) (.mul (.mul .one (.atom entry1360)) (.atom entry302))) (.nat 2))]

#print axioms traceBlocks2856
end Erdos1020.Slice.Traces.Moments.Code
