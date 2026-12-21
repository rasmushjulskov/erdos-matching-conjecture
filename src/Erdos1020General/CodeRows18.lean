import Erdos1020General.CodeRows17

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr14054 : Term Entry := (.sub (.sub (.atom entry533) (.mul (.arg (.name .D)) (.atom entry10))) (.mul (.arg (.name .E)) (.atom entry36)))
def expr14055 : Term Entry := (.mul (.mul .one .one) expr14054)
def expr14078 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry528) (.mul (.arg (.name .D)) (.atom entry9))) (.mul (.arg (.name .E)) (.atom entry35))))
def expr14084 : Term Entry := (.sub (.sub (.atom entry516) (.mul (.arg (.name .D)) (.atom entry8))) (.mul (.arg (.name .E)) (.atom entry33)))
def expr14085 : Term Entry := (.mul (.mul .one .one) expr14084)
def expr14119 : Term Entry := (.sub (.sub (.atom entry511) (.mul (.arg (.name .D)) (.atom entry6))) (.mul (.arg (.name .E)) (.atom entry31)))
def expr14120 : Term Entry := (.mul (.mul .one .one) expr14119)
def expr14131 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry513) (.mul (.arg (.name .D)) (.atom entry7))) (.mul (.arg (.name .E)) (.atom entry32))))
def expr14138 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry508) (.mul (.arg (.name .D)) (.atom entry5))) (.mul (.arg (.name .E)) (.atom entry30))))
def expr14145 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry625) (.mul (.arg (.name .D)) (.atom entry25))) (.mul (.arg (.name .E)) (.atom entry51))))
def expr14151 : Term Entry := (.sub (.sub (.atom entry504) (.mul (.arg (.name .D)) (.atom entry4))) (.mul (.arg (.name .E)) (.atom entry29)))
def expr14152 : Term Entry := (.mul (.mul .one .one) expr14151)
def traceBlocks3648 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) expr13927) (.mul (.mul (.atom entry416) .one) expr13927)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr13927) (.mul (.mul (.atom entry1358) .one) expr13927)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr13927) (.mul (.mul (.atom entry1353) .one) expr13927)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr13927) (.mul (.mul (.atom entry1360) .one) expr13927)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr13927) (.mul (.mul (.atom entry1361) .one) expr13927)) (.nat 2)), (.div (.add expr14055 expr14055) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr14054) (.mul (.mul expr7851 .one) expr14054)) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry545) (.mul (.arg (.name .D)) (.atom entry11))) (.mul (.arg (.name .E)) (.atom entry37)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry578) (.mul (.arg (.name .D)) (.atom entry15))) (.mul (.arg (.name .E)) (.atom entry41))))) (.nat 2)),
  (.div (.add expr14078 expr14078) (.nat 2)), (.div (.add expr14085 expr14085) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr14084) (.mul (.mul expr7851 .one) expr14084)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr14084) (.mul (.mul (.pow expr7851 2) .one) expr14084)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr14084) (.mul (.mul (.atom entry416) .one) expr14084)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr14084) (.mul (.mul (.atom entry1358) .one) expr14084)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr14084) (.mul (.mul (.atom entry1353) .one) expr14084)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr14084) (.mul (.mul (.atom entry1360) .one) expr14084)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr14084) (.mul (.mul (.atom entry1361) .one) expr14084)) (.nat 2)), (.div (.add expr14120 expr14120) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr14119) (.mul (.mul expr7851 .one) expr14119)) (.nat 2)), (.div (.add expr14131 expr14131) (.nat 2)),
  (.div (.add expr14138 expr14138) (.nat 2)), (.div (.add expr14145 expr14145) (.nat 2)),
  (.div (.add expr14152 expr14152) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr14151) (.mul (.mul expr7851 .one) expr14151)) (.nat 2))]
def expr14186 : Term Entry := (.sub (.sub (.atom entry499) (.mul (.arg (.name .D)) (.atom entry2))) (.mul (.arg (.name .E)) (.atom entry27)))
def expr14187 : Term Entry := (.mul (.mul .one .one) expr14186)
def expr14198 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry501) (.mul (.arg (.name .D)) (.atom entry3))) (.mul (.arg (.name .E)) (.atom entry28))))
def expr14205 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry496) (.mul (.arg (.name .D)) (.atom entry1))) (.mul (.arg (.name .E)) (.atom entry26))))
def expr14224 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry622) (.mul (.arg (.name .D)) (.atom entry22))) (.mul (.arg (.name .E)) (.atom entry48))))
def expr14227 : Term Entry := (.mul (.mul .one .one) (.atom entry106))
def expr14230 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry106))
def expr14231 : Term Entry := (.mul (.mul .one expr7851) (.atom entry106))
def expr14234 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry106))
def expr14248 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry106))
def expr14249 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry106))
def expr14252 : Term Entry := (.mul (.mul (.atom entry416) expr7851) (.atom entry106))
def expr14253 : Term Entry := (.mul (.mul expr7851 (.atom entry416)) (.atom entry106))
def expr14263 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry106))
def expr14264 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry106))
def traceBlocks3672 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr14151) (.mul (.mul (.pow expr7851 2) .one) expr14151)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr14151) (.mul (.mul (.atom entry416) .one) expr14151)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr14151) (.mul (.mul (.atom entry1358) .one) expr14151)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr14151) (.mul (.mul (.atom entry1353) .one) expr14151)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr14151) (.mul (.mul (.atom entry1360) .one) expr14151)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr14151) (.mul (.mul (.atom entry1361) .one) expr14151)) (.nat 2)),
  (.div (.add expr14187 expr14187) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr14186) (.mul (.mul expr7851 .one) expr14186)) (.nat 2)),
  (.div (.add expr14198 expr14198) (.nat 2)), (.div (.add expr14205 expr14205) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry623) (.mul (.arg (.name .D)) (.atom entry23))) (.mul (.arg (.name .E)) (.atom entry49)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry624) (.mul (.arg (.name .D)) (.atom entry24))) (.mul (.arg (.name .E)) (.atom entry50))))) (.nat 2)), (.div (.add expr14224 expr14224) (.nat 2)),
  (.div (.add expr14227 expr14227) (.nat 2)), (.div (.add expr14230 expr14231) (.nat 2)),
  (.div (.add expr14234 expr14234) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry106)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry106)) (.mul expr9293 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry106)) (.mul expr9297 (.atom entry106))) (.nat 2)),
  (.div (.add expr14248 expr14249) (.nat 2)), (.div (.add expr14252 expr14253) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry106)) (.mul expr9313 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry106)) (.mul expr1899 (.atom entry106))) (.nat 2)),
  (.div (.add expr14263 expr14264) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry106)) (.mul expr9326 (.atom entry106))) (.nat 2))]
def expr14305 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry106))
def expr14306 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry106))
def expr14332 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry106))
def expr14333 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry106))
def traceBlocks3696 : List (Term Entry) := [
  (.div (.add (.mul expr9330 (.atom entry106)) (.mul expr9332 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry106)) (.mul expr1943 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry106)) (.mul expr1947 (.atom entry106))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry106)) (.mul (.mul .one (.atom entry1353)) (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry106)) (.mul expr9351 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry106)) (.mul expr9357 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry106)) (.mul expr9363 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry106)) (.mul expr9369 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry106)) (.mul expr9373 (.atom entry106))) (.nat 2)), (.div (.add expr14305 expr14306) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry106)) (.mul expr9385 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry106)) (.mul expr9391 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry106)) (.mul expr9397 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry106)) (.mul expr9403 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry106)) (.mul expr9409 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry106)) (.mul expr9413 (.atom entry106))) (.nat 2)),
  (.div (.add expr14332 expr14333) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry106)) (.mul expr9425 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry106)) (.mul expr9431 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry106)) (.mul expr9437 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry106)) (.mul expr9443 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry106)) (.mul expr9449 (.atom entry106))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry106)) (.mul expr9455 (.atom entry106))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry106)) (.mul expr9459 (.atom entry106))) (.nat 2))]
def expr14363 : Term Entry := (.mul (.mul .one .one) (.atom entry99))
def expr14366 : Term Entry := (.mul (.mul .one expr7851) (.atom entry99))
def expr14367 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry99))
def expr14374 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry99))
def expr14375 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry99))
def expr14378 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry99))
def expr14379 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry99))
def expr14386 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry99))
def expr14387 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry99))
def expr14390 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry99))
def expr14391 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry99))
def expr14395 : Term Entry := (.mul (.mul .one .one) (.atom entry96))
def expr14397 : Term Entry := (.div (.add expr14395 expr14395) (.nat 2))
def expr14400 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry99))
def expr14427 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry96))
def expr14428 : Term Entry := (.mul (.mul .one expr7851) (.atom entry96))
def expr14431 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry96))
def expr14434 : Term Entry := (.mul (.mul .one .one) (.atom entry103))
def traceBlocks3720 : List (Term Entry) := [
  (.div (.add expr14363 expr14363) (.nat 2)), (.div (.add expr14366 expr14367) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry99)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry99))) (.nat 2)), (.div (.add expr14374 expr14375) (.nat 2)),
  (.div (.add expr14378 expr14379) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry99)) (.mul (.mul (.atom entry1353) .one) (.atom entry99))) (.nat 2)),
  (.div (.add expr14386 expr14387) (.nat 2)), (.div (.add expr14390 expr14391) (.nat 2)),
  expr14397, (.div (.add expr14367 expr14366) (.nat 2)),
  (.div (.add expr14400 expr14400) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry99)) (.mul expr9291 (.atom entry99))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry99)) (.mul (.mul (.atom entry416) expr7851) (.atom entry99))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry99)) (.mul expr9324 (.atom entry99))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry99)) (.mul expr9349 (.atom entry99))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry99)) (.mul expr9383 (.atom entry99))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry99)) (.mul expr9423 (.atom entry99))) (.nat 2)), (.div (.add expr14427 expr14428) (.nat 2)),
  (.div (.add expr14431 expr14431) (.nat 2)), (.div (.add expr14434 expr14434) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry103)) (.mul (.mul expr7851 .one) (.atom entry103))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry103)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry103))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry103)) (.mul (.mul (.atom entry416) .one) (.atom entry103))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry103)) (.mul (.mul (.atom entry1358) .one) (.atom entry103))) (.nat 2))]
def expr14476 : Term Entry := (.mul (.mul .one .one) (.atom entry102))
def expr14506 : Term Entry := (.mul (.mul .one .one) (.atom entry94))
def expr14520 : Term Entry := (.mul (.mul .one .one) (.atom entry93))
def expr14523 : Term Entry := (.mul (.mul .one .one) (.atom entry91))
def expr14526 : Term Entry := (.mul (.mul .one expr7851) (.atom entry91))
def expr14527 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry91))
def expr14534 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry91))
def expr14535 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry91))
def expr14538 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry91))
def expr14539 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry91))
def traceBlocks3744 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry103)) (.mul (.mul (.atom entry1353) .one) (.atom entry103))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry103)) (.mul (.mul (.atom entry1360) .one) (.atom entry103))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry103)) (.mul (.mul (.atom entry1361) .one) (.atom entry103))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry101)) (.mul (.mul .one .one) (.atom entry97))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry101)) (.mul (.mul expr7851 .one) (.atom entry97))) (.nat 2)), (.div (.add expr14476 expr14476) (.nat 2)),
  expr14397, (.div (.add expr14428 expr14427) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry96)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry96))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry96)) (.mul (.mul (.atom entry416) .one) (.atom entry96))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry96)) (.mul (.mul (.atom entry1358) .one) (.atom entry96))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry96)) (.mul (.mul (.atom entry1353) .one) (.atom entry96))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry96)) (.mul (.mul (.atom entry1360) .one) (.atom entry96))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry96)) (.mul (.mul (.atom entry1361) .one) (.atom entry96))) (.nat 2)),
  (.div (.add expr14506 expr14506) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry94)) (.mul (.mul expr7851 .one) (.atom entry94))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry95)) (.mul (.mul .one .one) (.atom entry100))) (.nat 2)), (.div (.add expr14520 expr14520) (.nat 2)),
  (.div (.add expr14523 expr14523) (.nat 2)), (.div (.add expr14526 expr14527) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry91)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry91))) (.nat 2)), (.div (.add expr14534 expr14535) (.nat 2)),
  (.div (.add expr14538 expr14539) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry91)) (.mul (.mul (.atom entry1353) .one) (.atom entry91))) (.nat 2))]
def expr14546 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry91))
def expr14547 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry91))
def expr14550 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry91))
def expr14551 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry91))
def expr14555 : Term Entry := (.mul (.mul .one .one) (.atom entry89))
def expr14558 : Term Entry := (.mul (.mul .one expr7851) (.atom entry89))
def expr14559 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry89))
def expr14563 : Term Entry := (.mul (.mul .one .one) (.atom entry90))
def expr14567 : Term Entry := (.mul (.mul .one .one) (.atom entry88))
def expr14571 : Term Entry := (.mul (.mul .one .one) (.atom entry110))
def expr14574 : Term Entry := (.mul (.mul .one .one) (.atom entry87))
def expr14577 : Term Entry := (.mul (.mul .one expr7851) (.atom entry87))
def expr14578 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry87))
def expr14585 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry87))
def expr14586 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry87))
def expr14589 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry87))
def expr14590 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry87))
def expr14597 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry87))
def expr14598 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry87))
def expr14601 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry87))
def expr14602 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry87))
def expr14606 : Term Entry := (.mul (.mul .one .one) (.atom entry85))
def expr14609 : Term Entry := (.mul (.mul .one expr7851) (.atom entry85))
def expr14610 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry85))
def expr14614 : Term Entry := (.mul (.mul .one .one) (.atom entry86))
def expr14618 : Term Entry := (.mul (.mul .one .one) (.atom entry84))
def expr14628 : Term Entry := (.mul (.mul .one .one) (.atom entry107))
def expr14635 : Term Entry := (.sub expr14523 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14227) (.mul (.div .one (.arg (.name .m))) expr14574))))
def expr14656 : Term Entry := (.sub (.mul (.mul expr7851 expr7851) (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14234) (.mul (.div .one (.arg (.name .m))) (.mul (.mul expr7851 expr7851) (.atom entry87))))))
def traceBlocks3768 : List (Term Entry) := [
  (.div (.add expr14546 expr14547) (.nat 2)), (.div (.add expr14550 expr14551) (.nat 2)),
  (.div (.add expr14555 expr14555) (.nat 2)), (.div (.add expr14558 expr14559) (.nat 2)),
  (.div (.add expr14563 expr14563) (.nat 2)), (.div (.add expr14567 expr14567) (.nat 2)),
  (.div (.add expr14571 expr14571) (.nat 2)), (.div (.add expr14574 expr14574) (.nat 2)),
  (.div (.add expr14577 expr14578) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry87)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry87))) (.nat 2)),
  (.div (.add expr14585 expr14586) (.nat 2)), (.div (.add expr14589 expr14590) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry87)) (.mul (.mul (.atom entry1353) .one) (.atom entry87))) (.nat 2)), (.div (.add expr14597 expr14598) (.nat 2)),
  (.div (.add expr14601 expr14602) (.nat 2)), (.div (.add expr14606 expr14606) (.nat 2)),
  (.div (.add expr14609 expr14610) (.nat 2)), (.div (.add expr14614 expr14614) (.nat 2)),
  (.div (.add expr14618 expr14618) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry108)) (.mul (.mul .one .one) (.atom entry109))) (.nat 2)),
  (.div (.add expr14628 expr14628) (.nat 2)), (.div (.add expr14635 expr14635) (.nat 2)),
  (.div (.add (.sub expr14527 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14230) (.mul (.div .one (.arg (.name .m))) expr14578)))) (.sub expr14526 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14231) (.mul (.div .one (.arg (.name .m))) expr14577))))) (.nat 2)), (.div (.add expr14656 expr14656) (.nat 2))]
def expr14685 : Term Entry := (.add (.sub (.mul (.mul (.atom entry416) expr7851) (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14252) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) expr7851) (.atom entry87)))))) (.sub (.mul (.mul expr7851 (.atom entry416)) (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14253) (.mul (.div .one (.arg (.name .m))) (.mul (.mul expr7851 (.atom entry416)) (.atom entry87)))))))
def expr14693 : Term Entry := (.sub (.mul expr1899 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1899 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr1899 (.atom entry87))))))
def expr14722 : Term Entry := (.add (.sub (.mul expr9324 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9324 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9324 (.atom entry87)))))) (.sub (.mul expr9326 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9326 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9326 (.atom entry87)))))))
def expr14738 : Term Entry := (.add (.sub (.mul expr1941 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1941 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr1941 (.atom entry87)))))) (.sub (.mul expr1943 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1943 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr1943 (.atom entry87)))))))
def expr14746 : Term Entry := (.sub (.mul expr1947 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1947 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr1947 (.atom entry87))))))
def expr14775 : Term Entry := (.add (.sub (.mul expr9383 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9383 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9383 (.atom entry87)))))) (.sub (.mul expr9385 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9385 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9385 (.atom entry87)))))))
def expr14791 : Term Entry := (.add (.sub (.mul expr9395 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9395 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9395 (.atom entry87)))))) (.sub (.mul expr9397 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9397 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9397 (.atom entry87)))))))
def expr14807 : Term Entry := (.add (.sub (.mul expr9401 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9401 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9401 (.atom entry87)))))) (.sub (.mul expr9403 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9403 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9403 (.atom entry87)))))))
def expr14815 : Term Entry := (.sub (.mul expr9413 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9413 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9413 (.atom entry87))))))
def expr14844 : Term Entry := (.add (.sub (.mul expr9423 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9423 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9423 (.atom entry87)))))) (.sub (.mul expr9425 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9425 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9425 (.atom entry87)))))))
def expr14860 : Term Entry := (.add (.sub (.mul expr9435 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9435 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9435 (.atom entry87)))))) (.sub (.mul expr9437 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9437 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9437 (.atom entry87)))))))
def expr14876 : Term Entry := (.add (.sub (.mul expr9441 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9441 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9441 (.atom entry87)))))) (.sub (.mul expr9443 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9443 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9443 (.atom entry87)))))))
def expr14892 : Term Entry := (.add (.sub (.mul expr9453 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9453 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9453 (.atom entry87)))))) (.sub (.mul expr9455 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9455 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9455 (.atom entry87)))))))
def expr14900 : Term Entry := (.sub (.mul expr9459 (.atom entry91)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr9459 (.atom entry106))) (.mul (.div .one (.arg (.name .m))) (.mul expr9459 (.atom entry87))))))
def expr14907 : Term Entry := (.sub expr14555 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14363) (.mul (.div .one (.arg (.name .m))) expr14606))))
def expr14936 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry416)) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14374) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry416)) (.atom entry85)))))) (.sub (.mul (.mul (.atom entry416) .one) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14375) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry416) .one) (.atom entry85)))))))
def expr14952 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1358)) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14378) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1358)) (.atom entry85)))))) (.sub (.mul (.mul (.atom entry1358) .one) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14379) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1358) .one) (.atom entry85)))))))
def expr14968 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1360)) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14386) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1360)) (.atom entry85)))))) (.sub (.mul (.mul (.atom entry1360) .one) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14387) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1360) .one) (.atom entry85)))))))
def expr14984 : Term Entry := (.add (.sub (.mul (.mul .one (.atom entry1361)) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14390) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one (.atom entry1361)) (.atom entry85)))))) (.sub (.mul (.mul (.atom entry1361) .one) (.atom entry89)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14391) (.mul (.div .one (.arg (.name .m))) (.mul (.mul (.atom entry1361) .one) (.atom entry85)))))))
def traceBlocks3792 : List (Term Entry) := [
  (.div (.add (.sub expr14535 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14248) (.mul (.div .one (.arg (.name .m))) expr14586)))) (.sub expr14534 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14249) (.mul (.div .one (.arg (.name .m))) expr14585))))) (.nat 2)), (.div expr14685 (.nat 2)),
  (.div (.add expr14693 expr14693) (.nat 2)), (.div (.add (.sub expr14539 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14263) (.mul (.div .one (.arg (.name .m))) expr14590)))) (.sub expr14538 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14264) (.mul (.div .one (.arg (.name .m))) expr14589))))) (.nat 2)),
  (.div expr14722 (.nat 2)), (.div expr14738 (.nat 2)),
  (.div (.add expr14746 expr14746) (.nat 2)), (.div (.add (.sub expr14547 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14305) (.mul (.div .one (.arg (.name .m))) expr14598)))) (.sub expr14546 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14306) (.mul (.div .one (.arg (.name .m))) expr14597))))) (.nat 2)),
  (.div expr14775 (.nat 2)), (.div expr14791 (.nat 2)),
  (.div expr14807 (.nat 2)), (.div (.add expr14815 expr14815) (.nat 2)),
  (.div (.add (.sub expr14551 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14332) (.mul (.div .one (.arg (.name .m))) expr14602)))) (.sub expr14550 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14333) (.mul (.div .one (.arg (.name .m))) expr14601))))) (.nat 2)), (.div expr14844 (.nat 2)),
  (.div expr14860 (.nat 2)), (.div expr14876 (.nat 2)),
  (.div expr14892 (.nat 2)), (.div (.add expr14900 expr14900) (.nat 2)),
  (.div (.add expr14907 expr14907) (.nat 2)), (.div (.add (.sub expr14558 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14366) (.mul (.div .one (.arg (.name .m))) expr14609)))) (.sub expr14559 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14367) (.mul (.div .one (.arg (.name .m))) expr14610))))) (.nat 2)),
  (.div expr14936 (.nat 2)), (.div expr14952 (.nat 2)),
  (.div expr14968 (.nat 2)), (.div expr14984 (.nat 2))]
def expr14990 : Term Entry := (.sub expr14567 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr14395) (.mul (.div .one (.arg (.name .m))) expr14618))))
def expr14993 : Term Entry := (.mul (.mul .one .one) (.atom entry133))
def expr14996 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry133))
def expr14997 : Term Entry := (.mul (.mul .one expr7851) (.atom entry133))
def expr15000 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry133))
def expr15014 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry133))
def expr15015 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry133))
def expr15018 : Term Entry := (.mul (.mul (.atom entry416) expr7851) (.atom entry133))
def expr15019 : Term Entry := (.mul (.mul expr7851 (.atom entry416)) (.atom entry133))
def expr15029 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry133))
def expr15030 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry133))
def expr15071 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry133))
def expr15072 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry133))
def traceBlocks3816 : List (Term Entry) := [
  (.div (.add expr14990 expr14990) (.nat 2)), (.div (.add expr14993 expr14993) (.nat 2)),
  (.div (.add expr14996 expr14997) (.nat 2)), (.div (.add expr15000 expr15000) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry133)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry133)) (.mul expr9293 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry133)) (.mul expr9297 (.atom entry133))) (.nat 2)), (.div (.add expr15014 expr15015) (.nat 2)),
  (.div (.add expr15018 expr15019) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry133)) (.mul expr9313 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry133)) (.mul expr1899 (.atom entry133))) (.nat 2)), (.div (.add expr15029 expr15030) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry133)) (.mul expr9326 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry133)) (.mul expr9332 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry133)) (.mul expr1943 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry133)) (.mul expr1947 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry133)) (.mul (.mul .one (.atom entry1353)) (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry133)) (.mul expr9351 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry133)) (.mul expr9357 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry133)) (.mul expr9363 (.atom entry133))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry133)) (.mul expr9369 (.atom entry133))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry133)) (.mul expr9373 (.atom entry133))) (.nat 2)),
  (.div (.add expr15071 expr15072) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry133)) (.mul expr9385 (.atom entry133))) (.nat 2))]

#print axioms traceBlocks3816
end Erdos1020.Slice.Traces.Moments.Code
