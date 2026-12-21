import Erdos1020General.CodeRows18

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr15098 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry133))
def expr15099 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry133))
def expr15129 : Term Entry := (.mul (.mul .one .one) (.atom entry126))
def expr15132 : Term Entry := (.mul (.mul .one expr7851) (.atom entry126))
def expr15133 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry126))
def expr15140 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry126))
def expr15141 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry126))
def expr15144 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry126))
def expr15145 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry126))
def expr15152 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry126))
def expr15153 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry126))
def expr15156 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry126))
def expr15157 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry126))
def expr15161 : Term Entry := (.mul (.mul .one .one) (.atom entry123))
def expr15163 : Term Entry := (.div (.add expr15161 expr15161) (.nat 2))
def expr15166 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry126))
def traceBlocks3840 : List (Term Entry) := [
  (.div (.add (.mul expr9389 (.atom entry133)) (.mul expr9391 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry133)) (.mul expr9397 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry133)) (.mul expr9403 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry133)) (.mul expr9409 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry133)) (.mul expr9413 (.atom entry133))) (.nat 2)), (.div (.add expr15098 expr15099) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry133)) (.mul expr9425 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry133)) (.mul expr9431 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry133)) (.mul expr9437 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry133)) (.mul expr9443 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9447 (.atom entry133)) (.mul expr9449 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry133)) (.mul expr9455 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry133)) (.mul expr9459 (.atom entry133))) (.nat 2)), (.div (.add expr15129 expr15129) (.nat 2)),
  (.div (.add expr15132 expr15133) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry126)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry126))) (.nat 2)),
  (.div (.add expr15140 expr15141) (.nat 2)), (.div (.add expr15144 expr15145) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry126)) (.mul (.mul (.atom entry1353) .one) (.atom entry126))) (.nat 2)), (.div (.add expr15152 expr15153) (.nat 2)),
  (.div (.add expr15156 expr15157) (.nat 2)), expr15163,
  (.div (.add expr15133 expr15132) (.nat 2)), (.div (.add expr15166 expr15166) (.nat 2))]
def expr15193 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry123))
def expr15194 : Term Entry := (.mul (.mul .one expr7851) (.atom entry123))
def expr15197 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry123))
def expr15200 : Term Entry := (.mul (.mul .one .one) (.atom entry130))
def expr15242 : Term Entry := (.mul (.mul .one .one) (.atom entry129))
def traceBlocks3864 : List (Term Entry) := [
  (.div (.add (.mul expr9293 (.atom entry126)) (.mul expr9291 (.atom entry126))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry126)) (.mul (.mul (.atom entry416) expr7851) (.atom entry126))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry126)) (.mul expr9324 (.atom entry126))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry126)) (.mul expr9349 (.atom entry126))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry126)) (.mul expr9383 (.atom entry126))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry126)) (.mul expr9423 (.atom entry126))) (.nat 2)),
  (.div (.add expr15193 expr15194) (.nat 2)), (.div (.add expr15197 expr15197) (.nat 2)),
  (.div (.add expr15200 expr15200) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry130)) (.mul (.mul expr7851 .one) (.atom entry130))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry130)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry130))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry130)) (.mul (.mul (.atom entry416) .one) (.atom entry130))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry130)) (.mul (.mul (.atom entry1358) .one) (.atom entry130))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry130)) (.mul (.mul (.atom entry1353) .one) (.atom entry130))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry130)) (.mul (.mul (.atom entry1360) .one) (.atom entry130))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry130)) (.mul (.mul (.atom entry1361) .one) (.atom entry130))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry128)) (.mul (.mul .one .one) (.atom entry124))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry128)) (.mul (.mul expr7851 .one) (.atom entry124))) (.nat 2)),
  (.div (.add expr15242 expr15242) (.nat 2)), expr15163,
  (.div (.add expr15194 expr15193) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry123)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry123))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry123)) (.mul (.mul (.atom entry416) .one) (.atom entry123))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry123)) (.mul (.mul (.atom entry1358) .one) (.atom entry123))) (.nat 2))]
def expr15272 : Term Entry := (.mul (.mul .one .one) (.atom entry121))
def expr15286 : Term Entry := (.mul (.mul .one .one) (.atom entry120))
def expr15289 : Term Entry := (.mul (.mul .one .one) (.atom entry118))
def expr15292 : Term Entry := (.mul (.mul .one expr7851) (.atom entry118))
def expr15293 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry118))
def expr15300 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry118))
def expr15301 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry118))
def expr15304 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry118))
def expr15305 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry118))
def expr15312 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry118))
def expr15313 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry118))
def expr15316 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry118))
def expr15317 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry118))
def expr15321 : Term Entry := (.mul (.mul .one .one) (.atom entry116))
def expr15324 : Term Entry := (.mul (.mul .one expr7851) (.atom entry116))
def expr15325 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry116))
def expr15329 : Term Entry := (.mul (.mul .one .one) (.atom entry117))
def expr15333 : Term Entry := (.mul (.mul .one .one) (.atom entry115))
def expr15337 : Term Entry := (.mul (.mul .one .one) (.atom entry137))
def expr15340 : Term Entry := (.mul (.mul .one .one) (.atom entry114))
def expr15343 : Term Entry := (.mul (.mul .one expr7851) (.atom entry114))
def expr15344 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry114))
def expr15351 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry114))
def expr15352 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry114))
def traceBlocks3888 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry123)) (.mul (.mul (.atom entry1353) .one) (.atom entry123))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry123)) (.mul (.mul (.atom entry1360) .one) (.atom entry123))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry123)) (.mul (.mul (.atom entry1361) .one) (.atom entry123))) (.nat 2)), (.div (.add expr15272 expr15272) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry121)) (.mul (.mul expr7851 .one) (.atom entry121))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry122)) (.mul (.mul .one .one) (.atom entry127))) (.nat 2)),
  (.div (.add expr15286 expr15286) (.nat 2)), (.div (.add expr15289 expr15289) (.nat 2)),
  (.div (.add expr15292 expr15293) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry118)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry118))) (.nat 2)),
  (.div (.add expr15300 expr15301) (.nat 2)), (.div (.add expr15304 expr15305) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry118)) (.mul (.mul (.atom entry1353) .one) (.atom entry118))) (.nat 2)), (.div (.add expr15312 expr15313) (.nat 2)),
  (.div (.add expr15316 expr15317) (.nat 2)), (.div (.add expr15321 expr15321) (.nat 2)),
  (.div (.add expr15324 expr15325) (.nat 2)), (.div (.add expr15329 expr15329) (.nat 2)),
  (.div (.add expr15333 expr15333) (.nat 2)), (.div (.add expr15337 expr15337) (.nat 2)),
  (.div (.add expr15340 expr15340) (.nat 2)), (.div (.add expr15343 expr15344) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry114)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry114))) (.nat 2)), (.div (.add expr15351 expr15352) (.nat 2))]
def expr15355 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry114))
def expr15356 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry114))
def expr15363 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry114))
def expr15364 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry114))
def expr15367 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry114))
def expr15368 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry114))
def expr15372 : Term Entry := (.mul (.mul .one .one) (.atom entry112))
def expr15375 : Term Entry := (.mul (.mul .one expr7851) (.atom entry112))
def expr15376 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry112))
def expr15380 : Term Entry := (.mul (.mul .one .one) (.atom entry113))
def expr15384 : Term Entry := (.mul (.mul .one .one) (.atom entry111))
def expr15394 : Term Entry := (.mul (.mul .one .one) (.atom entry134))
def expr15397 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry149))
def expr15398 : Term Entry := (.mul (.mul .one expr7851) (.atom entry149))
def expr15401 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry149))
def expr15429 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry145))
def expr15430 : Term Entry := (.mul (.mul .one expr7851) (.atom entry145))
def expr15433 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry145))
def expr15442 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry143))
def expr15443 : Term Entry := (.mul (.mul .one expr7851) (.atom entry143))
def expr15447 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry141))
def expr15448 : Term Entry := (.mul (.mul .one expr7851) (.atom entry141))
def expr15452 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry139))
def expr15453 : Term Entry := (.mul (.mul .one expr7851) (.atom entry139))
def traceBlocks3912 : List (Term Entry) := [
  (.div (.add expr15355 expr15356) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry114)) (.mul (.mul (.atom entry1353) .one) (.atom entry114))) (.nat 2)),
  (.div (.add expr15363 expr15364) (.nat 2)), (.div (.add expr15367 expr15368) (.nat 2)),
  (.div (.add expr15372 expr15372) (.nat 2)), (.div (.add expr15375 expr15376) (.nat 2)),
  (.div (.add expr15380 expr15380) (.nat 2)), (.div (.add expr15384 expr15384) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry135)) (.mul (.mul .one .one) (.atom entry136))) (.nat 2)), (.div (.add expr15394 expr15394) (.nat 2)),
  (.div (.add expr15397 expr15398) (.nat 2)), (.div (.add expr15401 expr15401) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry149)) (.mul expr9291 (.atom entry149))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry149)) (.mul (.mul (.atom entry416) expr7851) (.atom entry149))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry149)) (.mul expr9324 (.atom entry149))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry149)) (.mul expr9349 (.atom entry149))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry149)) (.mul expr9383 (.atom entry149))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry149)) (.mul expr9423 (.atom entry149))) (.nat 2)),
  (.div (.add expr15429 expr15430) (.nat 2)), (.div (.add expr15433 expr15433) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry147)) (.mul (.mul .one expr7851) (.atom entry147))) (.nat 2)), (.div (.add expr15442 expr15443) (.nat 2)),
  (.div (.add expr15447 expr15448) (.nat 2)), (.div (.add expr15452 expr15453) (.nat 2))]
def expr15456 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry155))
def expr15459 : Term Entry := (.mul (.mul .one .one) (.atom entry149))
def expr15468 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry149))
def expr15469 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry149))
def expr15472 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry149))
def expr15473 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry149))
def expr15480 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry149))
def expr15481 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry149))
def expr15484 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry149))
def expr15485 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry149))
def expr15488 : Term Entry := (.mul (.mul .one .one) (.atom entry145))
def expr15490 : Term Entry := (.div (.add expr15488 expr15488) (.nat 2))
def expr15492 : Term Entry := (.div (.add expr15430 expr15429) (.nat 2))
def expr15493 : Term Entry := (.mul (.mul .one .one) (.atom entry147))
def expr15496 : Term Entry := (.mul (.mul .one .one) (.atom entry143))
def expr15498 : Term Entry := (.div (.add expr15496 expr15496) (.nat 2))
def expr15499 : Term Entry := (.mul (.mul .one .one) (.atom entry141))
def expr15502 : Term Entry := (.mul (.mul .one .one) (.atom entry139))
def expr15508 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry155)) (.mul (.mul expr7851 .one) (.atom entry155))) (.nat 2))
def expr15509 : Term Entry := (.mul (.mul .one .one) (.atom entry155))
def expr15511 : Term Entry := (.div (.add expr15509 expr15509) (.nat 2))
def traceBlocks3936 : List (Term Entry) := [
  (.div (.add expr15456 expr15456) (.nat 2)), (.div (.add expr15459 expr15459) (.nat 2)),
  (.div (.add expr15398 expr15397) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry149)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry149))) (.nat 2)),
  (.div (.add expr15468 expr15469) (.nat 2)), (.div (.add expr15472 expr15473) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry149)) (.mul (.mul (.atom entry1353) .one) (.atom entry149))) (.nat 2)), (.div (.add expr15480 expr15481) (.nat 2)),
  (.div (.add expr15484 expr15485) (.nat 2)), expr15490,
  expr15492, (.div (.add expr15493 expr15493) (.nat 2)),
  expr15498, (.div (.add expr15499 expr15499) (.nat 2)),
  (.div (.add expr15502 expr15502) (.nat 2)), expr15508,
  expr15511, expr15511,
  expr15508, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry155)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry155))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry155)) (.mul (.mul (.atom entry416) .one) (.atom entry155))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry155)) (.mul (.mul (.atom entry1358) .one) (.atom entry155))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry155)) (.mul (.mul (.atom entry1353) .one) (.atom entry155))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry155)) (.mul (.mul (.atom entry1360) .one) (.atom entry155))) (.nat 2))]
def expr15537 : Term Entry := (.mul (.mul .one .one) (.atom entry153))
def expr15539 : Term Entry := (.div (.add expr15537 expr15537) (.nat 2))
def expr15543 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry153)) (.mul (.mul expr7851 .one) (.atom entry153))) (.nat 2))
def expr15545 : Term Entry := (.mul (.mul .one .one) (.atom entry154))
def expr15549 : Term Entry := (.mul (.mul .one .one) (.atom entry152))
def expr15551 : Term Entry := (.div (.add expr15549 expr15549) (.nat 2))
def expr15553 : Term Entry := (.mul (.mul .one .one) (.atom entry151))
def expr15557 : Term Entry := (.mul (.mul .one .one) (.atom entry150))
def expr15565 : Term Entry := (.mul (.mul .one .one) (.atom entry157))
def expr15569 : Term Entry := (.mul (.mul .one .one) (.atom entry158))
def expr15605 : Term Entry := (.mul (.mul .one .one) (.atom entry142))
def expr15609 : Term Entry := (.mul (.mul .one .one) (.atom entry140))
def expr15613 : Term Entry := (.mul (.mul .one .one) (.atom entry138))
def traceBlocks3960 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry155)) (.mul (.mul (.atom entry1361) .one) (.atom entry155))) (.nat 2)), expr15539,
  expr15543, (.div (.add expr15545 expr15545) (.nat 2)),
  expr15551, (.div (.add expr15553 expr15553) (.nat 2)),
  (.div (.add expr15557 expr15557) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry157)) (.mul (.mul expr7851 .one) (.atom entry157))) (.nat 2)),
  (.div (.add expr15565 expr15565) (.nat 2)), (.div (.add expr15569 expr15569) (.nat 2)),
  expr15490, expr15492,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry145)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry145))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry145)) (.mul (.mul (.atom entry416) .one) (.atom entry145))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry145)) (.mul (.mul (.atom entry1358) .one) (.atom entry145))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry145)) (.mul (.mul (.atom entry1353) .one) (.atom entry145))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry145)) (.mul (.mul (.atom entry1360) .one) (.atom entry145))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry145)) (.mul (.mul (.atom entry1361) .one) (.atom entry145))) (.nat 2)),
  expr15498, (.div (.add expr15443 expr15442) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry144)) (.mul (.mul .one .one) (.atom entry146))) (.nat 2)), (.div (.add expr15605 expr15605) (.nat 2)),
  (.div (.add expr15609 expr15609) (.nat 2)), (.div (.add expr15613 expr15613) (.nat 2))]
def expr15617 : Term Entry := (.mul (.mul .one .one) (.atom entry156))
def expr15624 : Term Entry := (.sub expr15289 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14993) (.mul (.div .one (.arg (.name .m))) expr15340))))
def expr15645 : Term Entry := (.sub (.mul (.mul expr7851 expr7851) (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15000) (.mul (.div .one (.arg (.name .m))) (.mul (.mul expr7851 expr7851) (.atom entry114))))))
def expr15674 : Term Entry := (.add (.sub (.mul (.mul (.atom entry416) expr7851) (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15018) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) expr7851) (.atom entry114)))))) (.sub (.mul (.mul expr7851 (.atom entry416)) (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15019) (.mul (.div .one (.arg (.name .m))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry114)))))))
def expr15682 : Term Entry := (.sub (.mul expr1899 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1899 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr1899 (.atom entry114))))))
def expr15711 : Term Entry := (.add (.sub (.mul expr9324 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9324 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9324 (.atom entry114)))))) (.sub (.mul expr9326 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9326 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9326 (.atom entry114)))))))
def expr15727 : Term Entry := (.add (.sub (.mul expr1941 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1941 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr1941 (.atom entry114)))))) (.sub (.mul expr1943 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1943 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr1943 (.atom entry114)))))))
def expr15735 : Term Entry := (.sub (.mul expr1947 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1947 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr1947 (.atom entry114))))))
def expr15764 : Term Entry := (.add (.sub (.mul expr9383 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9383 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9383 (.atom entry114)))))) (.sub (.mul expr9385 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9385 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9385 (.atom entry114)))))))
def expr15780 : Term Entry := (.add (.sub (.mul expr9395 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9395 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9395 (.atom entry114)))))) (.sub (.mul expr9397 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9397 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9397 (.atom entry114)))))))
def expr15796 : Term Entry := (.add (.sub (.mul expr9401 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9401 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9401 (.atom entry114)))))) (.sub (.mul expr9403 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9403 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9403 (.atom entry114)))))))
def expr15804 : Term Entry := (.sub (.mul expr9413 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9413 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9413 (.atom entry114))))))
def expr15833 : Term Entry := (.add (.sub (.mul expr9423 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9423 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9423 (.atom entry114)))))) (.sub (.mul expr9425 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9425 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9425 (.atom entry114)))))))
def expr15849 : Term Entry := (.add (.sub (.mul expr9435 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9435 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9435 (.atom entry114)))))) (.sub (.mul expr9437 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9437 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9437 (.atom entry114)))))))
def expr15865 : Term Entry := (.add (.sub (.mul expr9441 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9441 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9441 (.atom entry114)))))) (.sub (.mul expr9443 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9443 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9443 (.atom entry114)))))))
def expr15881 : Term Entry := (.add (.sub (.mul expr9453 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9453 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9453 (.atom entry114)))))) (.sub (.mul expr9455 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9455 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9455 (.atom entry114)))))))
def traceBlocks3984 : List (Term Entry) := [
  expr15543, expr15539,
  (.div (.add expr15617 expr15617) (.nat 2)), expr15551,
  (.div (.add expr15624 expr15624) (.nat 2)), (.div (.add (.sub expr15293 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14996) (.mul (.div .one (.arg (.name .m))) expr15344)))) (.sub expr15292 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14997) (.mul (.div .one (.arg (.name .m))) expr15343))))) (.nat 2)),
  (.div (.add expr15645 expr15645) (.nat 2)), (.div (.add (.sub expr15301 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15014) (.mul (.div .one (.arg (.name .m))) expr15352)))) (.sub expr15300 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15015) (.mul (.div .one (.arg (.name .m))) expr15351))))) (.nat 2)),
  (.div expr15674 (.nat 2)), (.div (.add expr15682 expr15682) (.nat 2)),
  (.div (.add (.sub expr15305 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15029) (.mul (.div .one (.arg (.name .m))) expr15356)))) (.sub expr15304 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15030) (.mul (.div .one (.arg (.name .m))) expr15355))))) (.nat 2)), (.div expr15711 (.nat 2)),
  (.div expr15727 (.nat 2)), (.div (.add expr15735 expr15735) (.nat 2)),
  (.div (.add (.sub expr15313 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15071) (.mul (.div .one (.arg (.name .m))) expr15364)))) (.sub expr15312 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15072) (.mul (.div .one (.arg (.name .m))) expr15363))))) (.nat 2)), (.div expr15764 (.nat 2)),
  (.div expr15780 (.nat 2)), (.div expr15796 (.nat 2)),
  (.div (.add expr15804 expr15804) (.nat 2)), (.div (.add (.sub expr15317 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15098) (.mul (.div .one (.arg (.name .m))) expr15368)))) (.sub expr15316 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15099) (.mul (.div .one (.arg (.name .m))) expr15367))))) (.nat 2)),
  (.div expr15833 (.nat 2)), (.div expr15849 (.nat 2)),
  (.div expr15865 (.nat 2)), (.div expr15881 (.nat 2))]
def expr15889 : Term Entry := (.sub (.mul expr9459 (.atom entry118)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9459 (.atom entry133))) (.mul (.div .one (.arg (.name .m))) (.mul expr9459 (.atom entry114))))))
def expr15896 : Term Entry := (.sub expr15321 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15129) (.mul (.div .one (.arg (.name .m))) expr15372))))
def expr15925 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry416)) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15140) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry416)) (.atom entry112)))))) (.sub (.mul (.mul (.atom entry416) .one) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15141) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) .one) (.atom entry112)))))))
def expr15941 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1358)) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15144) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1358)) (.atom entry112)))))) (.sub (.mul (.mul (.atom entry1358) .one) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15145) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1358) .one) (.atom entry112)))))))
def expr15957 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1360)) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15152) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1360)) (.atom entry112)))))) (.sub (.mul (.mul (.atom entry1360) .one) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15153) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1360) .one) (.atom entry112)))))))
def expr15973 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1361)) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15156) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1361)) (.atom entry112)))))) (.sub (.mul (.mul (.atom entry1361) .one) (.atom entry116)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15157) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1361) .one) (.atom entry112)))))))
def expr15979 : Term Entry := (.sub expr15333 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15161) (.mul (.div .one (.arg (.name .m))) expr15384))))
def expr15986 : Term Entry := (.sub expr15499 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15459) (.mul (.div .one (.arg (.name .m))) expr15502))))
def expr16015 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry416)) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15468) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry416)) (.atom entry139)))))) (.sub (.mul (.mul (.atom entry416) .one) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15469) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) .one) (.atom entry139)))))))
def expr16031 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1358)) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15472) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1358)) (.atom entry139)))))) (.sub (.mul (.mul (.atom entry1358) .one) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15473) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1358) .one) (.atom entry139)))))))
def expr16047 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1360)) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15480) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1360)) (.atom entry139)))))) (.sub (.mul (.mul (.atom entry1360) .one) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15481) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1360) .one) (.atom entry139)))))))
def expr16063 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1361)) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15484) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1361)) (.atom entry139)))))) (.sub (.mul (.mul (.atom entry1361) .one) (.atom entry141)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr15485) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1361) .one) (.atom entry139)))))))

#print axioms expr16063
end Erdos1020.Slice.Traces.Moments.Code
