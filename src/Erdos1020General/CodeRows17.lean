import Erdos1020General.CodeRows16

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr13061 : Term Entry := (.mul (.mul .one .one) (.atom entry25))
def expr13065 : Term Entry := (.mul (.mul .one .one) (.atom entry4))
def expr13097 : Term Entry := (.mul (.mul .one .one) (.atom entry2))
def expr13105 : Term Entry := (.mul (.mul .one .one) (.atom entry3))
def expr13109 : Term Entry := (.mul (.mul .one .one) (.atom entry1))
def expr13119 : Term Entry := (.mul (.mul .one .one) (.atom entry22))
def traceBlocks3384 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry8)) (.mul (.mul (.atom entry416) .one) (.atom entry8))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry8)) (.mul (.mul (.atom entry1358) .one) (.atom entry8))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry8)) (.mul (.mul (.atom entry1353) .one) (.atom entry8))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry8)) (.mul (.mul (.atom entry1360) .one) (.atom entry8))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry8)) (.mul (.mul (.atom entry1361) .one) (.atom entry8))) (.nat 2)), (.div (.add expr13045 expr13045) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry6)) (.mul (.mul expr7851 .one) (.atom entry6))) (.nat 2)), (.div (.add expr13053 expr13053) (.nat 2)),
  (.div (.add expr13057 expr13057) (.nat 2)), (.div (.add expr13061 expr13061) (.nat 2)),
  (.div (.add expr13065 expr13065) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry4)) (.mul (.mul expr7851 .one) (.atom entry4))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry4)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry4))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry4)) (.mul (.mul (.atom entry416) .one) (.atom entry4))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry4)) (.mul (.mul (.atom entry1358) .one) (.atom entry4))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry4)) (.mul (.mul (.atom entry1353) .one) (.atom entry4))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry4)) (.mul (.mul (.atom entry1360) .one) (.atom entry4))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry4)) (.mul (.mul (.atom entry1361) .one) (.atom entry4))) (.nat 2)),
  (.div (.add expr13097 expr13097) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry2)) (.mul (.mul expr7851 .one) (.atom entry2))) (.nat 2)),
  (.div (.add expr13105 expr13105) (.nat 2)), (.div (.add expr13109 expr13109) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry23)) (.mul (.mul .one .one) (.atom entry24))) (.nat 2)), (.div (.add expr13119 expr13119) (.nat 2))]
def expr13122 : Term Entry := (.mul (.mul .one .one) (.atom entry47))
def expr13129 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry47))
def traceBlocks3408 : List (Term Entry) := [
  (.div (.add expr13122 expr13122) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry47)) (.mul (.mul .one expr7851) (.atom entry47))) (.nat 2)),
  (.div (.add expr13129 expr13129) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry47)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry47)) (.mul expr9293 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry47)) (.mul expr9297 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry47)) (.mul (.mul .one (.atom entry416)) (.atom entry47))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry47)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry47)) (.mul expr9313 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry47)) (.mul expr1899 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry47)) (.mul (.mul .one (.atom entry1358)) (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry47)) (.mul expr9326 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9330 (.atom entry47)) (.mul expr9332 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry47)) (.mul expr1943 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry47)) (.mul expr1947 (.atom entry47))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry47)) (.mul (.mul .one (.atom entry1353)) (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry47)) (.mul expr9351 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry47)) (.mul expr9357 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry47)) (.mul expr9363 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry47)) (.mul expr9369 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry47)) (.mul expr9373 (.atom entry47))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry47)) (.mul (.mul .one (.atom entry1360)) (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry47)) (.mul expr9385 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry47)) (.mul expr9391 (.atom entry47))) (.nat 2))]
def expr13258 : Term Entry := (.mul (.mul .one .one) (.atom entry40))
def expr13261 : Term Entry := (.mul (.mul .one expr7851) (.atom entry40))
def expr13262 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry40))
def expr13290 : Term Entry := (.mul (.mul .one .one) (.atom entry38))
def expr13292 : Term Entry := (.div (.add expr13290 expr13290) (.nat 2))
def expr13295 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry40))
def traceBlocks3432 : List (Term Entry) := [
  (.div (.add (.mul expr9395 (.atom entry47)) (.mul expr9397 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry47)) (.mul expr9403 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry47)) (.mul expr9409 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry47)) (.mul expr9413 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry47)) (.mul (.mul .one (.atom entry1361)) (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry47)) (.mul expr9425 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry47)) (.mul expr9431 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry47)) (.mul expr9437 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry47)) (.mul expr9443 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry47)) (.mul expr9449 (.atom entry47))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry47)) (.mul expr9455 (.atom entry47))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry47)) (.mul expr9459 (.atom entry47))) (.nat 2)),
  (.div (.add expr13258 expr13258) (.nat 2)), (.div (.add expr13261 expr13262) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry40)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry40))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry40)) (.mul (.mul (.atom entry416) .one) (.atom entry40))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry40)) (.mul (.mul (.atom entry1358) .one) (.atom entry40))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry40)) (.mul (.mul (.atom entry1353) .one) (.atom entry40))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry40)) (.mul (.mul (.atom entry1360) .one) (.atom entry40))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry40)) (.mul (.mul (.atom entry1361) .one) (.atom entry40))) (.nat 2)),
  expr13292, (.div (.add expr13262 expr13261) (.nat 2)),
  (.div (.add expr13295 expr13295) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry40)) (.mul expr9291 (.atom entry40))) (.nat 2))]
def expr13322 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry38))
def expr13323 : Term Entry := (.mul (.mul .one expr7851) (.atom entry38))
def expr13326 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry38))
def expr13329 : Term Entry := (.mul (.mul .one .one) (.atom entry44))
def expr13371 : Term Entry := (.mul (.mul .one .one) (.atom entry43))
def traceBlocks3456 : List (Term Entry) := [
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry40)) (.mul (.mul (.atom entry416) expr7851) (.atom entry40))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry40)) (.mul expr9324 (.atom entry40))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry40)) (.mul expr9349 (.atom entry40))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry40)) (.mul expr9383 (.atom entry40))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry40)) (.mul expr9423 (.atom entry40))) (.nat 2)), (.div (.add expr13322 expr13323) (.nat 2)),
  (.div (.add expr13326 expr13326) (.nat 2)), (.div (.add expr13329 expr13329) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry44)) (.mul (.mul expr7851 .one) (.atom entry44))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry44)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry44))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry44)) (.mul (.mul (.atom entry416) .one) (.atom entry44))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry44)) (.mul (.mul (.atom entry1358) .one) (.atom entry44))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry44)) (.mul (.mul (.atom entry1353) .one) (.atom entry44))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry44)) (.mul (.mul (.atom entry1360) .one) (.atom entry44))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry44)) (.mul (.mul (.atom entry1361) .one) (.atom entry44))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry42)) (.mul (.mul .one .one) (.atom entry39))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry42)) (.mul (.mul expr7851 .one) (.atom entry39))) (.nat 2)), (.div (.add expr13371 expr13371) (.nat 2)),
  expr13292, (.div (.add expr13323 expr13322) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry38)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry38))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry38)) (.mul (.mul (.atom entry416) .one) (.atom entry38))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry38)) (.mul (.mul (.atom entry1358) .one) (.atom entry38))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry38)) (.mul (.mul (.atom entry1353) .one) (.atom entry38))) (.nat 2))]
def expr13401 : Term Entry := (.mul (.mul .one .one) (.atom entry36))
def expr13415 : Term Entry := (.mul (.mul .one .one) (.atom entry35))
def expr13419 : Term Entry := (.mul (.mul .one .one) (.atom entry33))
def expr13451 : Term Entry := (.mul (.mul .one .one) (.atom entry31))
def expr13459 : Term Entry := (.mul (.mul .one .one) (.atom entry32))
def expr13463 : Term Entry := (.mul (.mul .one .one) (.atom entry30))
def expr13467 : Term Entry := (.mul (.mul .one .one) (.atom entry51))
def expr13471 : Term Entry := (.mul (.mul .one .one) (.atom entry29))
def traceBlocks3480 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry38)) (.mul (.mul (.atom entry1360) .one) (.atom entry38))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry38)) (.mul (.mul (.atom entry1361) .one) (.atom entry38))) (.nat 2)),
  (.div (.add expr13401 expr13401) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry36)) (.mul (.mul expr7851 .one) (.atom entry36))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry37)) (.mul (.mul .one .one) (.atom entry41))) (.nat 2)), (.div (.add expr13415 expr13415) (.nat 2)),
  (.div (.add expr13419 expr13419) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry33)) (.mul (.mul expr7851 .one) (.atom entry33))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry33)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry33))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry33)) (.mul (.mul (.atom entry416) .one) (.atom entry33))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry33)) (.mul (.mul (.atom entry1358) .one) (.atom entry33))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry33)) (.mul (.mul (.atom entry1353) .one) (.atom entry33))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry33)) (.mul (.mul (.atom entry1360) .one) (.atom entry33))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry33)) (.mul (.mul (.atom entry1361) .one) (.atom entry33))) (.nat 2)),
  (.div (.add expr13451 expr13451) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry31)) (.mul (.mul expr7851 .one) (.atom entry31))) (.nat 2)),
  (.div (.add expr13459 expr13459) (.nat 2)), (.div (.add expr13463 expr13463) (.nat 2)),
  (.div (.add expr13467 expr13467) (.nat 2)), (.div (.add expr13471 expr13471) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry29)) (.mul (.mul expr7851 .one) (.atom entry29))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry29)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry29))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry29)) (.mul (.mul (.atom entry416) .one) (.atom entry29))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry29)) (.mul (.mul (.atom entry1358) .one) (.atom entry29))) (.nat 2))]
def expr13503 : Term Entry := (.mul (.mul .one .one) (.atom entry27))
def expr13511 : Term Entry := (.mul (.mul .one .one) (.atom entry28))
def expr13515 : Term Entry := (.mul (.mul .one .one) (.atom entry26))
def expr13525 : Term Entry := (.mul (.mul .one .one) (.atom entry48))
def expr13528 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry62))
def expr13529 : Term Entry := (.mul (.mul .one expr7851) (.atom entry62))
def expr13532 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry62))
def expr13560 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry59))
def expr13561 : Term Entry := (.mul (.mul .one expr7851) (.atom entry59))
def expr13564 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry59))
def expr13573 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry57))
def expr13574 : Term Entry := (.mul (.mul .one expr7851) (.atom entry57))
def expr13587 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry68))
def traceBlocks3504 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry29)) (.mul (.mul (.atom entry1353) .one) (.atom entry29))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry29)) (.mul (.mul (.atom entry1360) .one) (.atom entry29))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry29)) (.mul (.mul (.atom entry1361) .one) (.atom entry29))) (.nat 2)), (.div (.add expr13503 expr13503) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry27)) (.mul (.mul expr7851 .one) (.atom entry27))) (.nat 2)), (.div (.add expr13511 expr13511) (.nat 2)),
  (.div (.add expr13515 expr13515) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry49)) (.mul (.mul .one .one) (.atom entry50))) (.nat 2)),
  (.div (.add expr13525 expr13525) (.nat 2)), (.div (.add expr13528 expr13529) (.nat 2)),
  (.div (.add expr13532 expr13532) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry62)) (.mul expr9291 (.atom entry62))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry62)) (.mul (.mul (.atom entry416) expr7851) (.atom entry62))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry62)) (.mul expr9324 (.atom entry62))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry62)) (.mul expr9349 (.atom entry62))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry62)) (.mul expr9383 (.atom entry62))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry62)) (.mul expr9423 (.atom entry62))) (.nat 2)), (.div (.add expr13560 expr13561) (.nat 2)),
  (.div (.add expr13564 expr13564) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry61)) (.mul (.mul .one expr7851) (.atom entry61))) (.nat 2)),
  (.div (.add expr13573 expr13574) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry55)) (.mul (.mul .one expr7851) (.atom entry55))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry53)) (.mul (.mul .one expr7851) (.atom entry53))) (.nat 2)), (.div (.add expr13587 expr13587) (.nat 2))]
def expr13590 : Term Entry := (.mul (.mul .one .one) (.atom entry62))
def expr13619 : Term Entry := (.mul (.mul .one .one) (.atom entry59))
def expr13621 : Term Entry := (.div (.add expr13619 expr13619) (.nat 2))
def expr13623 : Term Entry := (.div (.add expr13561 expr13560) (.nat 2))
def expr13624 : Term Entry := (.mul (.mul .one .one) (.atom entry61))
def expr13627 : Term Entry := (.mul (.mul .one .one) (.atom entry57))
def expr13629 : Term Entry := (.div (.add expr13627 expr13627) (.nat 2))
def expr13630 : Term Entry := (.mul (.mul .one .one) (.atom entry55))
def expr13633 : Term Entry := (.mul (.mul .one .one) (.atom entry53))
def expr13639 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry68)) (.mul (.mul expr7851 .one) (.atom entry68))) (.nat 2))
def expr13640 : Term Entry := (.mul (.mul .one .one) (.atom entry68))
def expr13642 : Term Entry := (.div (.add expr13640 expr13640) (.nat 2))
def traceBlocks3528 : List (Term Entry) := [
  (.div (.add expr13590 expr13590) (.nat 2)), (.div (.add expr13529 expr13528) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry62)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry62))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry62)) (.mul (.mul (.atom entry416) .one) (.atom entry62))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry62)) (.mul (.mul (.atom entry1358) .one) (.atom entry62))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry62)) (.mul (.mul (.atom entry1353) .one) (.atom entry62))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry62)) (.mul (.mul (.atom entry1360) .one) (.atom entry62))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry62)) (.mul (.mul (.atom entry1361) .one) (.atom entry62))) (.nat 2)),
  expr13621, expr13623,
  (.div (.add expr13624 expr13624) (.nat 2)), expr13629,
  (.div (.add expr13630 expr13630) (.nat 2)), (.div (.add expr13633 expr13633) (.nat 2)),
  expr13639, expr13642,
  expr13642, expr13639,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry68)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry68))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry68)) (.mul (.mul (.atom entry416) .one) (.atom entry68))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry68)) (.mul (.mul (.atom entry1358) .one) (.atom entry68))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry68)) (.mul (.mul (.atom entry1353) .one) (.atom entry68))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry68)) (.mul (.mul (.atom entry1360) .one) (.atom entry68))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry68)) (.mul (.mul (.atom entry1361) .one) (.atom entry68))) (.nat 2))]
def expr13668 : Term Entry := (.mul (.mul .one .one) (.atom entry66))
def expr13670 : Term Entry := (.div (.add expr13668 expr13668) (.nat 2))
def expr13674 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry66)) (.mul (.mul expr7851 .one) (.atom entry66))) (.nat 2))
def expr13676 : Term Entry := (.mul (.mul .one .one) (.atom entry67))
def expr13680 : Term Entry := (.mul (.mul .one .one) (.atom entry65))
def expr13682 : Term Entry := (.div (.add expr13680 expr13680) (.nat 2))
def expr13684 : Term Entry := (.mul (.mul .one .one) (.atom entry64))
def expr13688 : Term Entry := (.mul (.mul .one .one) (.atom entry63))
def expr13695 : Term Entry := (.mul (.mul .one .one) (.atom entry70))
def expr13698 : Term Entry := (.mul (.mul .one .one) (.atom entry71))
def expr13734 : Term Entry := (.mul (.mul .one .one) (.atom entry56))
def expr13738 : Term Entry := (.mul (.mul .one .one) (.atom entry54))
def expr13742 : Term Entry := (.mul (.mul .one .one) (.atom entry52))
def traceBlocks3552 : List (Term Entry) := [
  expr13670, expr13674,
  (.div (.add expr13676 expr13676) (.nat 2)), expr13682,
  (.div (.add expr13684 expr13684) (.nat 2)), (.div (.add expr13688 expr13688) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry70)) (.mul (.mul expr7851 .one) (.atom entry70))) (.nat 2)), (.div (.add expr13695 expr13695) (.nat 2)),
  (.div (.add expr13698 expr13698) (.nat 2)), expr13621,
  expr13623, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry59)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry59))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry59)) (.mul (.mul (.atom entry416) .one) (.atom entry59))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry59)) (.mul (.mul (.atom entry1358) .one) (.atom entry59))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry59)) (.mul (.mul (.atom entry1353) .one) (.atom entry59))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry59)) (.mul (.mul (.atom entry1360) .one) (.atom entry59))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry59)) (.mul (.mul (.atom entry1361) .one) (.atom entry59))) (.nat 2)), expr13629,
  (.div (.add expr13574 expr13573) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry58)) (.mul (.mul .one .one) (.atom entry60))) (.nat 2)),
  (.div (.add expr13734 expr13734) (.nat 2)), (.div (.add expr13738 expr13738) (.nat 2)),
  (.div (.add expr13742 expr13742) (.nat 2)), expr13674]
def expr13746 : Term Entry := (.mul (.mul .one .one) (.atom entry69))
def expr13752 : Term Entry := (.sub (.sub (.atom entry621) (.mul (.arg (.name .D)) (.atom entry21))) (.mul (.arg (.name .E)) (.atom entry47)))
def expr13753 : Term Entry := (.mul (.mul .one .one) expr13752)
def expr13760 : Term Entry := (.mul (.mul expr7851 expr7851) expr13752)
def traceBlocks3576 : List (Term Entry) := [
  expr13670, (.div (.add expr13746 expr13746) (.nat 2)),
  expr13682, (.div (.add expr13753 expr13753) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) expr13752) (.mul (.mul .one expr7851) expr13752)) (.nat 2)), (.div (.add expr13760 expr13760) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr13752) (.mul (.mul .one (.pow expr7851 2)) expr13752)) (.nat 2)), (.div (.add (.mul expr9291 expr13752) (.mul expr9293 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9297 expr13752) (.mul expr9297 expr13752)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) expr13752) (.mul (.mul .one (.atom entry416)) expr13752)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) expr13752) (.mul (.mul expr7851 (.atom entry416)) expr13752)) (.nat 2)), (.div (.add (.mul expr9311 expr13752) (.mul expr9313 expr13752)) (.nat 2)),
  (.div (.add (.mul expr1899 expr13752) (.mul expr1899 expr13752)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) expr13752) (.mul (.mul .one (.atom entry1358)) expr13752)) (.nat 2)),
  (.div (.add (.mul expr9324 expr13752) (.mul expr9326 expr13752)) (.nat 2)), (.div (.add (.mul expr9330 expr13752) (.mul expr9332 expr13752)) (.nat 2)),
  (.div (.add (.mul expr1941 expr13752) (.mul expr1943 expr13752)) (.nat 2)), (.div (.add (.mul expr1947 expr13752) (.mul expr1947 expr13752)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) expr13752) (.mul (.mul .one (.atom entry1353)) expr13752)) (.nat 2)), (.div (.add (.mul expr9349 expr13752) (.mul expr9351 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9355 expr13752) (.mul expr9357 expr13752)) (.nat 2)), (.div (.add (.mul expr9361 expr13752) (.mul expr9363 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9367 expr13752) (.mul expr9369 expr13752)) (.nat 2)), (.div (.add (.mul expr9373 expr13752) (.mul expr9373 expr13752)) (.nat 2))]
def expr13892 : Term Entry := (.sub (.sub (.atom entry574) (.mul (.arg (.name .D)) (.atom entry14))) (.mul (.arg (.name .E)) (.atom entry40)))
def expr13893 : Term Entry := (.mul (.mul .one .one) expr13892)
def expr13896 : Term Entry := (.mul (.mul .one expr7851) expr13892)
def expr13897 : Term Entry := (.mul (.mul expr7851 .one) expr13892)
def expr13927 : Term Entry := (.sub (.sub (.atom entry548) (.mul (.arg (.name .D)) (.atom entry12))) (.mul (.arg (.name .E)) (.atom entry38)))
def expr13928 : Term Entry := (.mul (.mul .one .one) expr13927)
def expr13930 : Term Entry := (.div (.add expr13928 expr13928) (.nat 2))
def traceBlocks3600 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1360) .one) expr13752) (.mul (.mul .one (.atom entry1360)) expr13752)) (.nat 2)), (.div (.add (.mul expr9383 expr13752) (.mul expr9385 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9389 expr13752) (.mul expr9391 expr13752)) (.nat 2)), (.div (.add (.mul expr9395 expr13752) (.mul expr9397 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9401 expr13752) (.mul expr9403 expr13752)) (.nat 2)), (.div (.add (.mul expr9407 expr13752) (.mul expr9409 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9413 expr13752) (.mul expr9413 expr13752)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) expr13752) (.mul (.mul .one (.atom entry1361)) expr13752)) (.nat 2)),
  (.div (.add (.mul expr9423 expr13752) (.mul expr9425 expr13752)) (.nat 2)), (.div (.add (.mul expr9429 expr13752) (.mul expr9431 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9435 expr13752) (.mul expr9437 expr13752)) (.nat 2)), (.div (.add (.mul expr9441 expr13752) (.mul expr9443 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9447 expr13752) (.mul expr9449 expr13752)) (.nat 2)), (.div (.add (.mul expr9453 expr13752) (.mul expr9455 expr13752)) (.nat 2)),
  (.div (.add (.mul expr9459 expr13752) (.mul expr9459 expr13752)) (.nat 2)), (.div (.add expr13893 expr13893) (.nat 2)),
  (.div (.add expr13896 expr13897) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr13892) (.mul (.mul (.pow expr7851 2) .one) expr13892)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr13892) (.mul (.mul (.atom entry416) .one) expr13892)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr13892) (.mul (.mul (.atom entry1358) .one) expr13892)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr13892) (.mul (.mul (.atom entry1353) .one) expr13892)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr13892) (.mul (.mul (.atom entry1360) .one) expr13892)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr13892) (.mul (.mul (.atom entry1361) .one) expr13892)) (.nat 2)), expr13930]
def expr13933 : Term Entry := (.mul (.mul expr7851 expr7851) expr13892)
def expr13960 : Term Entry := (.mul (.mul expr7851 .one) expr13927)
def expr13961 : Term Entry := (.mul (.mul .one expr7851) expr13927)
def expr13964 : Term Entry := (.mul (.mul expr7851 expr7851) expr13927)
def expr13970 : Term Entry := (.sub (.sub (.atom entry596) (.mul (.arg (.name .D)) (.atom entry18))) (.mul (.arg (.name .E)) (.atom entry44)))
def expr13971 : Term Entry := (.mul (.mul .one .one) expr13970)
def expr14005 : Term Entry := (.sub (.sub (.atom entry581) (.mul (.arg (.name .D)) (.atom entry16))) (.mul (.arg (.name .E)) (.atom entry42)))
def expr14010 : Term Entry := (.sub (.sub (.atom entry560) (.mul (.arg (.name .D)) (.atom entry13))) (.mul (.arg (.name .E)) (.atom entry39)))
def expr14022 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry593) (.mul (.arg (.name .D)) (.atom entry17))) (.mul (.arg (.name .E)) (.atom entry43))))
def traceBlocks3624 : List (Term Entry) := [
  (.div (.add expr13897 expr13896) (.nat 2)), (.div (.add expr13933 expr13933) (.nat 2)),
  (.div (.add (.mul expr9293 expr13892) (.mul expr9291 expr13892)) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr13892) (.mul (.mul (.atom entry416) expr7851) expr13892)) (.nat 2)),
  (.div (.add (.mul expr9326 expr13892) (.mul expr9324 expr13892)) (.nat 2)), (.div (.add (.mul expr9351 expr13892) (.mul expr9349 expr13892)) (.nat 2)),
  (.div (.add (.mul expr9385 expr13892) (.mul expr9383 expr13892)) (.nat 2)), (.div (.add (.mul expr9425 expr13892) (.mul expr9423 expr13892)) (.nat 2)),
  (.div (.add expr13960 expr13961) (.nat 2)), (.div (.add expr13964 expr13964) (.nat 2)),
  (.div (.add expr13971 expr13971) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr13970) (.mul (.mul expr7851 .one) expr13970)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr13970) (.mul (.mul (.pow expr7851 2) .one) expr13970)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr13970) (.mul (.mul (.atom entry416) .one) expr13970)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr13970) (.mul (.mul (.atom entry1358) .one) expr13970)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr13970) (.mul (.mul (.atom entry1353) .one) expr13970)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr13970) (.mul (.mul (.atom entry1360) .one) expr13970)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr13970) (.mul (.mul (.atom entry1361) .one) expr13970)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr14005) (.mul (.mul .one .one) expr14010)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr14005) (.mul (.mul expr7851 .one) expr14010)) (.nat 2)),
  (.div (.add expr14022 expr14022) (.nat 2)), expr13930,
  (.div (.add expr13961 expr13960) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr13927) (.mul (.mul (.pow expr7851 2) .one) expr13927)) (.nat 2))]

#print axioms traceBlocks3624
end Erdos1020.Slice.Traces.Moments.Code
