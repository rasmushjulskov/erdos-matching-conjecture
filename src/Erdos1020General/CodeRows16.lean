import Erdos1020General.CodeRows15

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr12014 : Term Entry := (.mul (.mul .one .one) (.atom entry339))
def expr12017 : Term Entry := (.mul (.mul .one .one) (.atom entry335))
def expr12019 : Term Entry := (.div (.add expr12017 expr12017) (.nat 2))
def expr12020 : Term Entry := (.mul (.mul .one .one) (.atom entry333))
def expr12022 : Term Entry := (.div (.add expr12020 expr12020) (.nat 2))
def expr12023 : Term Entry := (.mul (.mul .one .one) (.atom entry331))
def expr12029 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry346)) (.mul (.mul expr7851 .one) (.atom entry346))) (.nat 2))
def expr12030 : Term Entry := (.mul (.mul .one .one) (.atom entry346))
def expr12032 : Term Entry := (.div (.add expr12030 expr12030) (.nat 2))
def expr12058 : Term Entry := (.mul (.mul .one .one) (.atom entry344))
def expr12060 : Term Entry := (.div (.add expr12058 expr12058) (.nat 2))
def expr12064 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry344)) (.mul (.mul expr7851 .one) (.atom entry344))) (.nat 2))
def expr12066 : Term Entry := (.mul (.mul .one .one) (.atom entry345))
def expr12070 : Term Entry := (.mul (.mul .one .one) (.atom entry343))
def expr12072 : Term Entry := (.div (.add expr12070 expr12070) (.nat 2))
def expr12074 : Term Entry := (.mul (.mul .one .one) (.atom entry342))
def expr12076 : Term Entry := (.div (.add expr12074 expr12074) (.nat 2))
def expr12078 : Term Entry := (.mul (.mul .one .one) (.atom entry341))
def expr12086 : Term Entry := (.mul (.mul .one .one) (.atom entry348))
def expr12090 : Term Entry := (.mul (.mul .one .one) (.atom entry349))
def traceBlocks3120 : List (Term Entry) := [
  expr12013, (.div (.add expr12014 expr12014) (.nat 2)),
  expr12019, expr12022,
  (.div (.add expr12023 expr12023) (.nat 2)), expr12029,
  expr12032, expr12032,
  expr12029, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry346)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry346))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry346)) (.mul (.mul (.atom entry416) .one) (.atom entry346))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry346)) (.mul (.mul (.atom entry1358) .one) (.atom entry346))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry346)) (.mul (.mul (.atom entry1353) .one) (.atom entry346))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry346)) (.mul (.mul (.atom entry1360) .one) (.atom entry346))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry346)) (.mul (.mul (.atom entry1361) .one) (.atom entry346))) (.nat 2)), expr12060,
  expr12064, (.div (.add expr12066 expr12066) (.nat 2)),
  expr12072, expr12076,
  (.div (.add expr12078 expr12078) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry348)) (.mul (.mul expr7851 .one) (.atom entry348))) (.nat 2)),
  (.div (.add expr12086 expr12086) (.nat 2)), (.div (.add expr12090 expr12090) (.nat 2))]
def expr12126 : Term Entry := (.mul (.mul .one .one) (.atom entry334))
def expr12130 : Term Entry := (.mul (.mul .one .one) (.atom entry332))
def expr12132 : Term Entry := (.div (.add expr12130 expr12130) (.nat 2))
def expr12134 : Term Entry := (.mul (.mul .one .one) (.atom entry330))
def expr12138 : Term Entry := (.mul (.mul .one .one) (.atom entry347))
def expr12143 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry314))
def traceBlocks3144 : List (Term Entry) := [
  expr12011, expr12013,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry337)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry337))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry337)) (.mul (.mul (.atom entry416) .one) (.atom entry337))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry337)) (.mul (.mul (.atom entry1358) .one) (.atom entry337))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry337)) (.mul (.mul (.atom entry1353) .one) (.atom entry337))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry337)) (.mul (.mul (.atom entry1360) .one) (.atom entry337))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry337)) (.mul (.mul (.atom entry1361) .one) (.atom entry337))) (.nat 2)),
  expr12019, (.div (.add expr11963 expr11962) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry336)) (.mul (.mul .one .one) (.atom entry338))) (.nat 2)), (.div (.add expr12126 expr12126) (.nat 2)),
  expr12132, (.div (.add expr12134 expr12134) (.nat 2)),
  expr12064, expr12060,
  (.div (.add expr12138 expr12138) (.nat 2)), expr12072,
  expr11809, (.div (.add expr11811 expr11810) (.nat 2)),
  (.div (.add expr12143 expr12143) (.nat 2)), (.div (.add expr11819 expr11818) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry314)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry314))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry314)) (.mul expr1899 (.atom entry314))) (.nat 2))]
def traceBlocks3168 : List (Term Entry) := [
  (.div (.add expr11823 expr11822) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry314)) (.mul expr9326 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry314)) (.mul expr1943 (.atom entry314))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry314)) (.mul expr1947 (.atom entry314))) (.nat 2)),
  (.div (.add expr11831 expr11830) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry314)) (.mul expr9385 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry314)) (.mul expr9397 (.atom entry314))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry314)) (.mul expr9403 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry314)) (.mul expr9413 (.atom entry314))) (.nat 2)), (.div (.add expr11835 expr11834) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry314)) (.mul expr9425 (.atom entry314))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry314)) (.mul expr9437 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry314)) (.mul expr9443 (.atom entry314))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry314)) (.mul expr9455 (.atom entry314))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry314)) (.mul expr9459 (.atom entry314))) (.nat 2)), expr11841,
  expr11845, (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry312)) (.mul (.mul (.atom entry416) .one) (.atom entry312))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry312)) (.mul (.mul (.atom entry1358) .one) (.atom entry312))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry312)) (.mul (.mul (.atom entry1360) .one) (.atom entry312))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry312)) (.mul (.mul (.atom entry1361) .one) (.atom entry312))) (.nat 2)), expr11853,
  expr12022, (.div (.add expr11968 expr11967) (.nat 2))]
def expr12243 : Term Entry := (.sub (.sub (.atom entry1149) (.mul (.arg (.name .D)) (.atom entry302))) (.mul (.arg (.name .E)) (.atom entry325)))
def expr12244 : Term Entry := (.mul (.mul .one .one) expr12243)
def expr12251 : Term Entry := (.mul (.mul expr7851 expr7851) expr12243)
def traceBlocks3192 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry333)) (.mul (.mul (.atom entry416) .one) (.atom entry333))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry333)) (.mul (.mul (.atom entry1358) .one) (.atom entry333))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry333)) (.mul (.mul (.atom entry1360) .one) (.atom entry333))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry333)) (.mul (.mul (.atom entry1361) .one) (.atom entry333))) (.nat 2)),
  expr12132, expr12076,
  (.div (.add expr12244 expr12244) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) expr12243) (.mul (.mul .one expr7851) expr12243)) (.nat 2)),
  (.div (.add expr12251 expr12251) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr12243) (.mul (.mul .one (.pow expr7851 2)) expr12243)) (.nat 2)),
  (.div (.add (.mul expr9291 expr12243) (.mul expr9293 expr12243)) (.nat 2)), (.div (.add (.mul expr9297 expr12243) (.mul expr9297 expr12243)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) expr12243) (.mul (.mul .one (.atom entry416)) expr12243)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) expr12243) (.mul (.mul expr7851 (.atom entry416)) expr12243)) (.nat 2)),
  (.div (.add (.mul expr9311 expr12243) (.mul expr9313 expr12243)) (.nat 2)), (.div (.add (.mul expr1899 expr12243) (.mul expr1899 expr12243)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) expr12243) (.mul (.mul .one (.atom entry1358)) expr12243)) (.nat 2)), (.div (.add (.mul expr9324 expr12243) (.mul expr9326 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9330 expr12243) (.mul expr9332 expr12243)) (.nat 2)), (.div (.add (.mul expr1941 expr12243) (.mul expr1943 expr12243)) (.nat 2)),
  (.div (.add (.mul expr1947 expr12243) (.mul expr1947 expr12243)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) expr12243) (.mul (.mul .one (.atom entry1353)) expr12243)) (.nat 2)),
  (.div (.add (.mul expr9349 expr12243) (.mul expr9351 expr12243)) (.nat 2)), (.div (.add (.mul expr9355 expr12243) (.mul expr9357 expr12243)) (.nat 2))]
def expr12383 : Term Entry := (.sub (.sub (.atom entry1102) (.mul (.arg (.name .D)) (.atom entry297))) (.mul (.arg (.name .E)) (.atom entry320)))
def expr12384 : Term Entry := (.mul (.mul .one .one) expr12383)
def expr12387 : Term Entry := (.mul (.mul .one expr7851) expr12383)
def expr12388 : Term Entry := (.mul (.mul expr7851 .one) expr12383)
def traceBlocks3216 : List (Term Entry) := [
  (.div (.add (.mul expr9361 expr12243) (.mul expr9363 expr12243)) (.nat 2)), (.div (.add (.mul expr9367 expr12243) (.mul expr9369 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9373 expr12243) (.mul expr9373 expr12243)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) expr12243) (.mul (.mul .one (.atom entry1360)) expr12243)) (.nat 2)),
  (.div (.add (.mul expr9383 expr12243) (.mul expr9385 expr12243)) (.nat 2)), (.div (.add (.mul expr9389 expr12243) (.mul expr9391 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9395 expr12243) (.mul expr9397 expr12243)) (.nat 2)), (.div (.add (.mul expr9401 expr12243) (.mul expr9403 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9407 expr12243) (.mul expr9409 expr12243)) (.nat 2)), (.div (.add (.mul expr9413 expr12243) (.mul expr9413 expr12243)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) expr12243) (.mul (.mul .one (.atom entry1361)) expr12243)) (.nat 2)), (.div (.add (.mul expr9423 expr12243) (.mul expr9425 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9429 expr12243) (.mul expr9431 expr12243)) (.nat 2)), (.div (.add (.mul expr9435 expr12243) (.mul expr9437 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9441 expr12243) (.mul expr9443 expr12243)) (.nat 2)), (.div (.add (.mul expr9447 expr12243) (.mul expr9449 expr12243)) (.nat 2)),
  (.div (.add (.mul expr9453 expr12243) (.mul expr9455 expr12243)) (.nat 2)), (.div (.add (.mul expr9459 expr12243) (.mul expr9459 expr12243)) (.nat 2)),
  (.div (.add expr12384 expr12384) (.nat 2)), (.div (.add expr12387 expr12388) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr12383) (.mul (.mul (.pow expr7851 2) .one) expr12383)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr12383) (.mul (.mul (.atom entry416) .one) expr12383)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr12383) (.mul (.mul (.atom entry1358) .one) expr12383)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr12383) (.mul (.mul (.atom entry1353) .one) expr12383)) (.nat 2))]
def expr12418 : Term Entry := (.sub (.sub (.atom entry1076) (.mul (.arg (.name .D)) (.atom entry295))) (.mul (.arg (.name .E)) (.atom entry318)))
def expr12419 : Term Entry := (.mul (.mul .one .one) expr12418)
def expr12421 : Term Entry := (.div (.add expr12419 expr12419) (.nat 2))
def expr12424 : Term Entry := (.mul (.mul expr7851 expr7851) expr12383)
def expr12451 : Term Entry := (.mul (.mul expr7851 .one) expr12418)
def expr12452 : Term Entry := (.mul (.mul .one expr7851) expr12418)
def expr12455 : Term Entry := (.mul (.mul expr7851 expr7851) expr12418)
def expr12461 : Term Entry := (.sub (.sub (.atom entry1124) (.mul (.arg (.name .D)) (.atom entry301))) (.mul (.arg (.name .E)) (.atom entry324)))
def expr12462 : Term Entry := (.mul (.mul .one .one) expr12461)
def expr12496 : Term Entry := (.sub (.sub (.atom entry1109) (.mul (.arg (.name .D)) (.atom entry299))) (.mul (.arg (.name .E)) (.atom entry322)))
def expr12501 : Term Entry := (.sub (.sub (.atom entry1088) (.mul (.arg (.name .D)) (.atom entry296))) (.mul (.arg (.name .E)) (.atom entry319)))
def expr12513 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1121) (.mul (.arg (.name .D)) (.atom entry300))) (.mul (.arg (.name .E)) (.atom entry323))))
def traceBlocks3240 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr12383) (.mul (.mul (.atom entry1360) .one) expr12383)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr12383) (.mul (.mul (.atom entry1361) .one) expr12383)) (.nat 2)),
  expr12421, (.div (.add expr12388 expr12387) (.nat 2)),
  (.div (.add expr12424 expr12424) (.nat 2)), (.div (.add (.mul expr9293 expr12383) (.mul expr9291 expr12383)) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr12383) (.mul (.mul (.atom entry416) expr7851) expr12383)) (.nat 2)), (.div (.add (.mul expr9326 expr12383) (.mul expr9324 expr12383)) (.nat 2)),
  (.div (.add (.mul expr9351 expr12383) (.mul expr9349 expr12383)) (.nat 2)), (.div (.add (.mul expr9385 expr12383) (.mul expr9383 expr12383)) (.nat 2)),
  (.div (.add (.mul expr9425 expr12383) (.mul expr9423 expr12383)) (.nat 2)), (.div (.add expr12451 expr12452) (.nat 2)),
  (.div (.add expr12455 expr12455) (.nat 2)), (.div (.add expr12462 expr12462) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr12461) (.mul (.mul expr7851 .one) expr12461)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr12461) (.mul (.mul (.pow expr7851 2) .one) expr12461)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr12461) (.mul (.mul (.atom entry416) .one) expr12461)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr12461) (.mul (.mul (.atom entry1358) .one) expr12461)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr12461) (.mul (.mul (.atom entry1353) .one) expr12461)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr12461) (.mul (.mul (.atom entry1360) .one) expr12461)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr12461) (.mul (.mul (.atom entry1361) .one) expr12461)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr12496) (.mul (.mul .one .one) expr12501)) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr12496) (.mul (.mul expr7851 .one) expr12501)) (.nat 2)), (.div (.add expr12513 expr12513) (.nat 2))]
def expr12545 : Term Entry := (.sub (.sub (.atom entry1061) (.mul (.arg (.name .D)) (.atom entry293))) (.mul (.arg (.name .E)) (.atom entry316)))
def expr12546 : Term Entry := (.mul (.mul .one .one) expr12545)
def expr12569 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1056) (.mul (.arg (.name .D)) (.atom entry292))) (.mul (.arg (.name .E)) (.atom entry315))))
def expr12605 : Term Entry := (.sub (.sub (.atom entry1037) (.mul (.arg (.name .D)) (.atom entry289))) (.mul (.arg (.name .E)) (.atom entry312)))
def expr12606 : Term Entry := (.mul (.mul .one .one) expr12605)
def expr12617 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1041) (.mul (.arg (.name .D)) (.atom entry290))) (.mul (.arg (.name .E)) (.atom entry313))))
def expr12624 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1034) (.mul (.arg (.name .D)) (.atom entry288))) (.mul (.arg (.name .E)) (.atom entry311))))
def traceBlocks3264 : List (Term Entry) := [
  expr12421, (.div (.add expr12452 expr12451) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr12418) (.mul (.mul (.pow expr7851 2) .one) expr12418)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr12418) (.mul (.mul (.atom entry416) .one) expr12418)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr12418) (.mul (.mul (.atom entry1358) .one) expr12418)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr12418) (.mul (.mul (.atom entry1353) .one) expr12418)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr12418) (.mul (.mul (.atom entry1360) .one) expr12418)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr12418) (.mul (.mul (.atom entry1361) .one) expr12418)) (.nat 2)),
  (.div (.add expr12546 expr12546) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr12545) (.mul (.mul expr7851 .one) expr12545)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1073) (.mul (.arg (.name .D)) (.atom entry294))) (.mul (.arg (.name .E)) (.atom entry317)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1106) (.mul (.arg (.name .D)) (.atom entry298))) (.mul (.arg (.name .E)) (.atom entry321))))) (.nat 2)), (.div (.add expr12569 expr12569) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr8491) (.mul (.mul .one .one) expr8491)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr8491) (.mul (.mul expr7851 .one) expr8491)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr8491) (.mul (.mul (.pow expr7851 2) .one) expr8491)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr8491) (.mul (.mul (.atom entry416) .one) expr8491)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr8491) (.mul (.mul (.atom entry1358) .one) expr8491)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr8491) (.mul (.mul (.atom entry1353) .one) expr8491)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr8491) (.mul (.mul (.atom entry1360) .one) expr8491)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr8491) (.mul (.mul (.atom entry1361) .one) expr8491)) (.nat 2)),
  (.div (.add expr12606 expr12606) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr12605) (.mul (.mul expr7851 .one) expr12605)) (.nat 2)),
  (.div (.add expr12617 expr12617) (.nat 2)), (.div (.add expr12624 expr12624) (.nat 2))]
def expr12631 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1153) (.mul (.arg (.name .D)) (.atom entry306))) (.mul (.arg (.name .E)) (.atom entry329))))
def expr12637 : Term Entry := (.sub (.sub (.atom entry1030) (.mul (.arg (.name .D)) (.atom entry287))) (.mul (.arg (.name .E)) (.atom entry310)))
def expr12638 : Term Entry := (.mul (.mul .one .one) expr12637)
def expr12672 : Term Entry := (.sub (.sub (.atom entry1023) (.mul (.arg (.name .D)) (.atom entry285))) (.mul (.arg (.name .E)) (.atom entry308)))
def expr12673 : Term Entry := (.mul (.mul .one .one) expr12672)
def expr12684 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1027) (.mul (.arg (.name .D)) (.atom entry286))) (.mul (.arg (.name .E)) (.atom entry309))))
def expr12691 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1020) (.mul (.arg (.name .D)) (.atom entry284))) (.mul (.arg (.name .E)) (.atom entry307))))
def expr12710 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1150) (.mul (.arg (.name .D)) (.atom entry303))) (.mul (.arg (.name .E)) (.atom entry326))))
def expr12714 : Term Entry := (.mul (.mul .one .one) (.atom entry21))
def expr12721 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry21))
def traceBlocks3288 : List (Term Entry) := [
  (.div (.add expr12631 expr12631) (.nat 2)), (.div (.add expr12638 expr12638) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr12637) (.mul (.mul expr7851 .one) expr12637)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr12637) (.mul (.mul (.pow expr7851 2) .one) expr12637)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr12637) (.mul (.mul (.atom entry416) .one) expr12637)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr12637) (.mul (.mul (.atom entry1358) .one) expr12637)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr12637) (.mul (.mul (.atom entry1353) .one) expr12637)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr12637) (.mul (.mul (.atom entry1360) .one) expr12637)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr12637) (.mul (.mul (.atom entry1361) .one) expr12637)) (.nat 2)), (.div (.add expr12673 expr12673) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr12672) (.mul (.mul expr7851 .one) expr12672)) (.nat 2)), (.div (.add expr12684 expr12684) (.nat 2)),
  (.div (.add expr12691 expr12691) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1151) (.mul (.arg (.name .D)) (.atom entry304))) (.mul (.arg (.name .E)) (.atom entry327)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1152) (.mul (.arg (.name .D)) (.atom entry305))) (.mul (.arg (.name .E)) (.atom entry328))))) (.nat 2)),
  (.div (.add expr12710 expr12710) (.nat 2)), (.div (.add expr12714 expr12714) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry21)) (.mul (.mul .one expr7851) (.atom entry21))) (.nat 2)), (.div (.add expr12721 expr12721) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry21)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry21)) (.mul expr9293 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry21)) (.mul expr9297 (.atom entry21))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry21)) (.mul (.mul .one (.atom entry416)) (.atom entry21))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry21)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry21)) (.mul expr9313 (.atom entry21))) (.nat 2))]
def traceBlocks3312 : List (Term Entry) := [
  (.div (.add (.mul expr1899 (.atom entry21)) (.mul expr1899 (.atom entry21))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry21)) (.mul (.mul .one (.atom entry1358)) (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry21)) (.mul expr9326 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry21)) (.mul expr9332 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry21)) (.mul expr1943 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry21)) (.mul expr1947 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry21)) (.mul (.mul .one (.atom entry1353)) (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry21)) (.mul expr9351 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry21)) (.mul expr9357 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry21)) (.mul expr9363 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry21)) (.mul expr9369 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry21)) (.mul expr9373 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry21)) (.mul (.mul .one (.atom entry1360)) (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry21)) (.mul expr9385 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9389 (.atom entry21)) (.mul expr9391 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry21)) (.mul expr9397 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry21)) (.mul expr9403 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry21)) (.mul expr9409 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry21)) (.mul expr9413 (.atom entry21))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry21)) (.mul (.mul .one (.atom entry1361)) (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry21)) (.mul expr9425 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry21)) (.mul expr9431 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry21)) (.mul expr9437 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry21)) (.mul expr9443 (.atom entry21))) (.nat 2))]
def expr12851 : Term Entry := (.mul (.mul .one .one) (.atom entry14))
def expr12854 : Term Entry := (.mul (.mul .one expr7851) (.atom entry14))
def expr12855 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry14))
def expr12883 : Term Entry := (.mul (.mul .one .one) (.atom entry12))
def expr12885 : Term Entry := (.div (.add expr12883 expr12883) (.nat 2))
def expr12888 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry14))
def expr12915 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry12))
def expr12916 : Term Entry := (.mul (.mul .one expr7851) (.atom entry12))
def expr12919 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry12))
def expr12923 : Term Entry := (.mul (.mul .one .one) (.atom entry18))
def traceBlocks3336 : List (Term Entry) := [
  (.div (.add (.mul expr9447 (.atom entry21)) (.mul expr9449 (.atom entry21))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry21)) (.mul expr9455 (.atom entry21))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry21)) (.mul expr9459 (.atom entry21))) (.nat 2)), (.div (.add expr12851 expr12851) (.nat 2)),
  (.div (.add expr12854 expr12855) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry14)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry14))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry14)) (.mul (.mul (.atom entry416) .one) (.atom entry14))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry14)) (.mul (.mul (.atom entry1358) .one) (.atom entry14))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry14)) (.mul (.mul (.atom entry1353) .one) (.atom entry14))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry14)) (.mul (.mul (.atom entry1360) .one) (.atom entry14))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry14)) (.mul (.mul (.atom entry1361) .one) (.atom entry14))) (.nat 2)), expr12885,
  (.div (.add expr12855 expr12854) (.nat 2)), (.div (.add expr12888 expr12888) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry14)) (.mul expr9291 (.atom entry14))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry14)) (.mul (.mul (.atom entry416) expr7851) (.atom entry14))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry14)) (.mul expr9324 (.atom entry14))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry14)) (.mul expr9349 (.atom entry14))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry14)) (.mul expr9383 (.atom entry14))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry14)) (.mul expr9423 (.atom entry14))) (.nat 2)),
  (.div (.add expr12915 expr12916) (.nat 2)), (.div (.add expr12919 expr12919) (.nat 2)),
  (.div (.add expr12923 expr12923) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry18)) (.mul (.mul expr7851 .one) (.atom entry18))) (.nat 2))]
def expr12965 : Term Entry := (.mul (.mul .one .one) (.atom entry17))
def expr12995 : Term Entry := (.mul (.mul .one .one) (.atom entry10))
def expr13009 : Term Entry := (.mul (.mul .one .one) (.atom entry9))
def expr13013 : Term Entry := (.mul (.mul .one .one) (.atom entry8))
def traceBlocks3360 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry18)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry18))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry18)) (.mul (.mul (.atom entry416) .one) (.atom entry18))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry18)) (.mul (.mul (.atom entry1358) .one) (.atom entry18))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry18)) (.mul (.mul (.atom entry1353) .one) (.atom entry18))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry18)) (.mul (.mul (.atom entry1360) .one) (.atom entry18))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry18)) (.mul (.mul (.atom entry1361) .one) (.atom entry18))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry16)) (.mul (.mul .one .one) (.atom entry13))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry16)) (.mul (.mul expr7851 .one) (.atom entry13))) (.nat 2)),
  (.div (.add expr12965 expr12965) (.nat 2)), expr12885,
  (.div (.add expr12916 expr12915) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry12)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry12))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry12)) (.mul (.mul (.atom entry416) .one) (.atom entry12))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry12)) (.mul (.mul (.atom entry1358) .one) (.atom entry12))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry12)) (.mul (.mul (.atom entry1353) .one) (.atom entry12))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry12)) (.mul (.mul (.atom entry1360) .one) (.atom entry12))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry12)) (.mul (.mul (.atom entry1361) .one) (.atom entry12))) (.nat 2)), (.div (.add expr12995 expr12995) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry10)) (.mul (.mul expr7851 .one) (.atom entry10))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry11)) (.mul (.mul .one .one) (.atom entry15))) (.nat 2)),
  (.div (.add expr13009 expr13009) (.nat 2)), (.div (.add expr13013 expr13013) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry8)) (.mul (.mul expr7851 .one) (.atom entry8))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry8)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry8))) (.nat 2))]
def expr13045 : Term Entry := (.mul (.mul .one .one) (.atom entry6))
def expr13053 : Term Entry := (.mul (.mul .one .one) (.atom entry7))
def expr13057 : Term Entry := (.mul (.mul .one .one) (.atom entry5))

#print axioms expr13057
end Erdos1020.Slice.Traces.Moments.Code
