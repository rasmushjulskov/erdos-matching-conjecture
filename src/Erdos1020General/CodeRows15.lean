import Erdos1020General.CodeRows14

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr11157 : Term Entry := (.mul (.mul .one .one) (.atom entry297))
def expr11160 : Term Entry := (.mul (.mul .one expr7851) (.atom entry297))
def expr11161 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry297))
def expr11189 : Term Entry := (.mul (.mul .one .one) (.atom entry295))
def expr11191 : Term Entry := (.div (.add expr11189 expr11189) (.nat 2))
def traceBlocks2880 : List (Term Entry) := [
  (.div (.add (.mul expr9383 (.atom entry302)) (.mul expr9385 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry302)) (.mul expr9391 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry302)) (.mul expr9397 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry302)) (.mul expr9403 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry302)) (.mul expr9409 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry302)) (.mul expr9413 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry302)) (.mul (.mul .one (.atom entry1361)) (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry302)) (.mul expr9425 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry302)) (.mul expr9431 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry302)) (.mul expr9437 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry302)) (.mul expr9443 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry302)) (.mul expr9449 (.atom entry302))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry302)) (.mul expr9455 (.atom entry302))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry302)) (.mul expr9459 (.atom entry302))) (.nat 2)),
  (.div (.add expr11157 expr11157) (.nat 2)), (.div (.add expr11160 expr11161) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry297)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry297))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry297)) (.mul (.mul (.atom entry416) .one) (.atom entry297))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry297)) (.mul (.mul (.atom entry1358) .one) (.atom entry297))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry297)) (.mul (.mul (.atom entry1353) .one) (.atom entry297))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry297)) (.mul (.mul (.atom entry1360) .one) (.atom entry297))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry297)) (.mul (.mul (.atom entry1361) .one) (.atom entry297))) (.nat 2)),
  expr11191, (.div (.add expr11161 expr11160) (.nat 2))]
def expr11194 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry297))
def expr11221 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry295))
def expr11222 : Term Entry := (.mul (.mul .one expr7851) (.atom entry295))
def expr11225 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry295))
def expr11229 : Term Entry := (.mul (.mul .one .one) (.atom entry301))
def expr11271 : Term Entry := (.mul (.mul .one .one) (.atom entry300))
def traceBlocks2904 : List (Term Entry) := [
  (.div (.add expr11194 expr11194) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry297)) (.mul expr9291 (.atom entry297))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry297)) (.mul (.mul (.atom entry416) expr7851) (.atom entry297))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry297)) (.mul expr9324 (.atom entry297))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry297)) (.mul expr9349 (.atom entry297))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry297)) (.mul expr9383 (.atom entry297))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry297)) (.mul expr9423 (.atom entry297))) (.nat 2)), (.div (.add expr11221 expr11222) (.nat 2)),
  (.div (.add expr11225 expr11225) (.nat 2)), (.div (.add expr11229 expr11229) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry301)) (.mul (.mul expr7851 .one) (.atom entry301))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry301)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry301))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry301)) (.mul (.mul (.atom entry416) .one) (.atom entry301))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry301)) (.mul (.mul (.atom entry1358) .one) (.atom entry301))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry301)) (.mul (.mul (.atom entry1353) .one) (.atom entry301))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry301)) (.mul (.mul (.atom entry1360) .one) (.atom entry301))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry301)) (.mul (.mul (.atom entry1361) .one) (.atom entry301))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry299)) (.mul (.mul .one .one) (.atom entry296))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry299)) (.mul (.mul expr7851 .one) (.atom entry296))) (.nat 2)), (.div (.add expr11271 expr11271) (.nat 2)),
  expr11191, (.div (.add expr11222 expr11221) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry295)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry295))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry295)) (.mul (.mul (.atom entry416) .one) (.atom entry295))) (.nat 2))]
def expr11301 : Term Entry := (.mul (.mul .one .one) (.atom entry293))
def expr11315 : Term Entry := (.mul (.mul .one .one) (.atom entry292))
def expr11318 : Term Entry := (.mul (.mul .one .one) (.atom entry291))
def expr11320 : Term Entry := (.div (.add expr11318 expr11318) (.nat 2))
def expr11321 : Term Entry := (.mul (.mul .one expr7851) (.atom entry291))
def expr11322 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry291))
def expr11329 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry291))
def expr11330 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry291))
def expr11333 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry291))
def expr11334 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry291))
def expr11341 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry291))
def expr11342 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry291))
def expr11345 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry291))
def expr11346 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry291))
def expr11350 : Term Entry := (.mul (.mul .one .one) (.atom entry289))
def expr11352 : Term Entry := (.div (.add expr11350 expr11350) (.nat 2))
def expr11356 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry289)) (.mul (.mul expr7851 .one) (.atom entry289))) (.nat 2))
def expr11358 : Term Entry := (.mul (.mul .one .one) (.atom entry290))
def expr11362 : Term Entry := (.mul (.mul .one .one) (.atom entry288))
def expr11364 : Term Entry := (.div (.add expr11362 expr11362) (.nat 2))
def expr11366 : Term Entry := (.mul (.mul .one .one) (.atom entry306))
def expr11370 : Term Entry := (.mul (.mul .one .one) (.atom entry287))
def traceBlocks2928 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry295)) (.mul (.mul (.atom entry1358) .one) (.atom entry295))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry295)) (.mul (.mul (.atom entry1353) .one) (.atom entry295))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry295)) (.mul (.mul (.atom entry1360) .one) (.atom entry295))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry295)) (.mul (.mul (.atom entry1361) .one) (.atom entry295))) (.nat 2)),
  (.div (.add expr11301 expr11301) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry293)) (.mul (.mul expr7851 .one) (.atom entry293))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry294)) (.mul (.mul .one .one) (.atom entry298))) (.nat 2)), (.div (.add expr11315 expr11315) (.nat 2)),
  expr11320, (.div (.add expr11321 expr11322) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry291)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry291))) (.nat 2)), (.div (.add expr11329 expr11330) (.nat 2)),
  (.div (.add expr11333 expr11334) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry291)) (.mul (.mul (.atom entry1353) .one) (.atom entry291))) (.nat 2)),
  (.div (.add expr11341 expr11342) (.nat 2)), (.div (.add expr11345 expr11346) (.nat 2)),
  expr11352, expr11356,
  (.div (.add expr11358 expr11358) (.nat 2)), expr11364,
  (.div (.add expr11366 expr11366) (.nat 2)), (.div (.add expr11370 expr11370) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry287)) (.mul (.mul expr7851 .one) (.atom entry287))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry287)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry287))) (.nat 2))]
def expr11402 : Term Entry := (.mul (.mul .one .one) (.atom entry285))
def expr11410 : Term Entry := (.mul (.mul .one .one) (.atom entry286))
def expr11414 : Term Entry := (.mul (.mul .one .one) (.atom entry284))
def expr11424 : Term Entry := (.mul (.mul .one .one) (.atom entry303))
def expr11429 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry291))
def traceBlocks2952 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry287)) (.mul (.mul (.atom entry416) .one) (.atom entry287))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry287)) (.mul (.mul (.atom entry1358) .one) (.atom entry287))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry287)) (.mul (.mul (.atom entry1353) .one) (.atom entry287))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry287)) (.mul (.mul (.atom entry1360) .one) (.atom entry287))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry287)) (.mul (.mul (.atom entry1361) .one) (.atom entry287))) (.nat 2)), (.div (.add expr11402 expr11402) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry285)) (.mul (.mul expr7851 .one) (.atom entry285))) (.nat 2)), (.div (.add expr11410 expr11410) (.nat 2)),
  (.div (.add expr11414 expr11414) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry304)) (.mul (.mul .one .one) (.atom entry305))) (.nat 2)),
  (.div (.add expr11424 expr11424) (.nat 2)), expr11320,
  (.div (.add expr11322 expr11321) (.nat 2)), (.div (.add expr11429 expr11429) (.nat 2)),
  (.div (.add expr11330 expr11329) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry291)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry291))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry291)) (.mul expr1899 (.atom entry291))) (.nat 2)), (.div (.add expr11334 expr11333) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry291)) (.mul expr9326 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry291)) (.mul expr1943 (.atom entry291))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry291)) (.mul expr1947 (.atom entry291))) (.nat 2)), (.div (.add expr11342 expr11341) (.nat 2)),
  (.div (.add (.mul expr9383 (.atom entry291)) (.mul expr9385 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry291)) (.mul expr9397 (.atom entry291))) (.nat 2))]
def expr11509 : Term Entry := (.mul (.mul .one .one) (.atom entry325))
def expr11516 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry325))
def traceBlocks2976 : List (Term Entry) := [
  (.div (.add (.mul expr9401 (.atom entry291)) (.mul expr9403 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry291)) (.mul expr9413 (.atom entry291))) (.nat 2)),
  (.div (.add expr11346 expr11345) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry291)) (.mul expr9425 (.atom entry291))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry291)) (.mul expr9437 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry291)) (.mul expr9443 (.atom entry291))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry291)) (.mul expr9455 (.atom entry291))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry291)) (.mul expr9459 (.atom entry291))) (.nat 2)),
  expr11352, expr11356,
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry289)) (.mul (.mul (.atom entry416) .one) (.atom entry289))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry289)) (.mul (.mul (.atom entry1358) .one) (.atom entry289))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry289)) (.mul (.mul (.atom entry1360) .one) (.atom entry289))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry289)) (.mul (.mul (.atom entry1361) .one) (.atom entry289))) (.nat 2)),
  expr11364, (.div (.add expr11509 expr11509) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry325)) (.mul (.mul .one expr7851) (.atom entry325))) (.nat 2)), (.div (.add expr11516 expr11516) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry325)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry325)) (.mul expr9293 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry325)) (.mul expr9297 (.atom entry325))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry325)) (.mul (.mul .one (.atom entry416)) (.atom entry325))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry325)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry325)) (.mul expr9313 (.atom entry325))) (.nat 2))]
def traceBlocks3000 : List (Term Entry) := [
  (.div (.add (.mul expr1899 (.atom entry325)) (.mul expr1899 (.atom entry325))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry325)) (.mul (.mul .one (.atom entry1358)) (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9324 (.atom entry325)) (.mul expr9326 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry325)) (.mul expr9332 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry325)) (.mul expr1943 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry325)) (.mul expr1947 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry325)) (.mul (.mul .one (.atom entry1353)) (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry325)) (.mul expr9351 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry325)) (.mul expr9357 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry325)) (.mul expr9363 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry325)) (.mul expr9369 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry325)) (.mul expr9373 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry325)) (.mul (.mul .one (.atom entry1360)) (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry325)) (.mul expr9385 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9389 (.atom entry325)) (.mul expr9391 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry325)) (.mul expr9397 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry325)) (.mul expr9403 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry325)) (.mul expr9409 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry325)) (.mul expr9413 (.atom entry325))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry325)) (.mul (.mul .one (.atom entry1361)) (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry325)) (.mul expr9425 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry325)) (.mul expr9431 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry325)) (.mul expr9437 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry325)) (.mul expr9443 (.atom entry325))) (.nat 2))]
def expr11646 : Term Entry := (.mul (.mul .one .one) (.atom entry320))
def expr11649 : Term Entry := (.mul (.mul .one expr7851) (.atom entry320))
def expr11650 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry320))
def expr11678 : Term Entry := (.mul (.mul .one .one) (.atom entry318))
def expr11680 : Term Entry := (.div (.add expr11678 expr11678) (.nat 2))
def expr11683 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry320))
def expr11710 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry318))
def expr11711 : Term Entry := (.mul (.mul .one expr7851) (.atom entry318))
def expr11714 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry318))
def expr11718 : Term Entry := (.mul (.mul .one .one) (.atom entry324))
def traceBlocks3024 : List (Term Entry) := [
  (.div (.add (.mul expr9447 (.atom entry325)) (.mul expr9449 (.atom entry325))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry325)) (.mul expr9455 (.atom entry325))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry325)) (.mul expr9459 (.atom entry325))) (.nat 2)), (.div (.add expr11646 expr11646) (.nat 2)),
  (.div (.add expr11649 expr11650) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry320)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry320))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry320)) (.mul (.mul (.atom entry416) .one) (.atom entry320))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry320)) (.mul (.mul (.atom entry1358) .one) (.atom entry320))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry320)) (.mul (.mul (.atom entry1353) .one) (.atom entry320))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry320)) (.mul (.mul (.atom entry1360) .one) (.atom entry320))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry320)) (.mul (.mul (.atom entry1361) .one) (.atom entry320))) (.nat 2)), expr11680,
  (.div (.add expr11650 expr11649) (.nat 2)), (.div (.add expr11683 expr11683) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry320)) (.mul expr9291 (.atom entry320))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry320)) (.mul (.mul (.atom entry416) expr7851) (.atom entry320))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry320)) (.mul expr9324 (.atom entry320))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry320)) (.mul expr9349 (.atom entry320))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry320)) (.mul expr9383 (.atom entry320))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry320)) (.mul expr9423 (.atom entry320))) (.nat 2)),
  (.div (.add expr11710 expr11711) (.nat 2)), (.div (.add expr11714 expr11714) (.nat 2)),
  (.div (.add expr11718 expr11718) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry324)) (.mul (.mul expr7851 .one) (.atom entry324))) (.nat 2))]
def expr11760 : Term Entry := (.mul (.mul .one .one) (.atom entry323))
def expr11790 : Term Entry := (.mul (.mul .one .one) (.atom entry316))
def expr11804 : Term Entry := (.mul (.mul .one .one) (.atom entry315))
def expr11807 : Term Entry := (.mul (.mul .one .one) (.atom entry314))
def expr11809 : Term Entry := (.div (.add expr11807 expr11807) (.nat 2))
def expr11810 : Term Entry := (.mul (.mul .one expr7851) (.atom entry314))
def expr11811 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry314))
def traceBlocks3048 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry324)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry324))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry324)) (.mul (.mul (.atom entry416) .one) (.atom entry324))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry324)) (.mul (.mul (.atom entry1358) .one) (.atom entry324))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry324)) (.mul (.mul (.atom entry1353) .one) (.atom entry324))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry324)) (.mul (.mul (.atom entry1360) .one) (.atom entry324))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry324)) (.mul (.mul (.atom entry1361) .one) (.atom entry324))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry322)) (.mul (.mul .one .one) (.atom entry319))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry322)) (.mul (.mul expr7851 .one) (.atom entry319))) (.nat 2)),
  (.div (.add expr11760 expr11760) (.nat 2)), expr11680,
  (.div (.add expr11711 expr11710) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry318)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry318))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry318)) (.mul (.mul (.atom entry416) .one) (.atom entry318))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry318)) (.mul (.mul (.atom entry1358) .one) (.atom entry318))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry318)) (.mul (.mul (.atom entry1353) .one) (.atom entry318))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry318)) (.mul (.mul (.atom entry1360) .one) (.atom entry318))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry318)) (.mul (.mul (.atom entry1361) .one) (.atom entry318))) (.nat 2)), (.div (.add expr11790 expr11790) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry316)) (.mul (.mul expr7851 .one) (.atom entry316))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry317)) (.mul (.mul .one .one) (.atom entry321))) (.nat 2)),
  (.div (.add expr11804 expr11804) (.nat 2)), expr11809,
  (.div (.add expr11810 expr11811) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry314)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry314))) (.nat 2))]
def expr11818 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry314))
def expr11819 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry314))
def expr11822 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry314))
def expr11823 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry314))
def expr11830 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry314))
def expr11831 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry314))
def expr11834 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry314))
def expr11835 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry314))
def expr11839 : Term Entry := (.mul (.mul .one .one) (.atom entry312))
def expr11841 : Term Entry := (.div (.add expr11839 expr11839) (.nat 2))
def expr11845 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry312)) (.mul (.mul expr7851 .one) (.atom entry312))) (.nat 2))
def expr11847 : Term Entry := (.mul (.mul .one .one) (.atom entry313))
def expr11851 : Term Entry := (.mul (.mul .one .one) (.atom entry311))
def expr11853 : Term Entry := (.div (.add expr11851 expr11851) (.nat 2))
def expr11855 : Term Entry := (.mul (.mul .one .one) (.atom entry329))
def expr11859 : Term Entry := (.mul (.mul .one .one) (.atom entry310))
def expr11891 : Term Entry := (.mul (.mul .one .one) (.atom entry308))
def expr11899 : Term Entry := (.mul (.mul .one .one) (.atom entry309))
def expr11903 : Term Entry := (.mul (.mul .one .one) (.atom entry307))
def expr11913 : Term Entry := (.mul (.mul .one .one) (.atom entry326))
def traceBlocks3072 : List (Term Entry) := [
  (.div (.add expr11818 expr11819) (.nat 2)), (.div (.add expr11822 expr11823) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry314)) (.mul (.mul (.atom entry1353) .one) (.atom entry314))) (.nat 2)), (.div (.add expr11830 expr11831) (.nat 2)),
  (.div (.add expr11834 expr11835) (.nat 2)), expr11841,
  expr11845, (.div (.add expr11847 expr11847) (.nat 2)),
  expr11853, (.div (.add expr11855 expr11855) (.nat 2)),
  (.div (.add expr11859 expr11859) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry310)) (.mul (.mul expr7851 .one) (.atom entry310))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry310)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry310))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry310)) (.mul (.mul (.atom entry416) .one) (.atom entry310))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry310)) (.mul (.mul (.atom entry1358) .one) (.atom entry310))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry310)) (.mul (.mul (.atom entry1353) .one) (.atom entry310))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry310)) (.mul (.mul (.atom entry1360) .one) (.atom entry310))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry310)) (.mul (.mul (.atom entry1361) .one) (.atom entry310))) (.nat 2)),
  (.div (.add expr11891 expr11891) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry308)) (.mul (.mul expr7851 .one) (.atom entry308))) (.nat 2)),
  (.div (.add expr11899 expr11899) (.nat 2)), (.div (.add expr11903 expr11903) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry327)) (.mul (.mul .one .one) (.atom entry328))) (.nat 2)), (.div (.add expr11913 expr11913) (.nat 2))]
def expr11917 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry340))
def expr11918 : Term Entry := (.mul (.mul .one expr7851) (.atom entry340))
def expr11921 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry340))
def expr11949 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry337))
def expr11950 : Term Entry := (.mul (.mul .one expr7851) (.atom entry337))
def expr11953 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry337))
def expr11962 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry335))
def expr11963 : Term Entry := (.mul (.mul .one expr7851) (.atom entry335))
def expr11967 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry333))
def expr11968 : Term Entry := (.mul (.mul .one expr7851) (.atom entry333))
def expr11977 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry346))
def expr11980 : Term Entry := (.mul (.mul .one .one) (.atom entry340))
def expr12009 : Term Entry := (.mul (.mul .one .one) (.atom entry337))
def expr12011 : Term Entry := (.div (.add expr12009 expr12009) (.nat 2))
def traceBlocks3096 : List (Term Entry) := [
  (.div (.add expr11917 expr11918) (.nat 2)), (.div (.add expr11921 expr11921) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry340)) (.mul expr9291 (.atom entry340))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry340)) (.mul (.mul (.atom entry416) expr7851) (.atom entry340))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry340)) (.mul expr9324 (.atom entry340))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry340)) (.mul expr9349 (.atom entry340))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry340)) (.mul expr9383 (.atom entry340))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry340)) (.mul expr9423 (.atom entry340))) (.nat 2)),
  (.div (.add expr11949 expr11950) (.nat 2)), (.div (.add expr11953 expr11953) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry339)) (.mul (.mul .one expr7851) (.atom entry339))) (.nat 2)), (.div (.add expr11962 expr11963) (.nat 2)),
  (.div (.add expr11967 expr11968) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry331)) (.mul (.mul .one expr7851) (.atom entry331))) (.nat 2)),
  (.div (.add expr11977 expr11977) (.nat 2)), (.div (.add expr11980 expr11980) (.nat 2)),
  (.div (.add expr11918 expr11917) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry340)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry340))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry340)) (.mul (.mul (.atom entry416) .one) (.atom entry340))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry340)) (.mul (.mul (.atom entry1358) .one) (.atom entry340))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry340)) (.mul (.mul (.atom entry1353) .one) (.atom entry340))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry340)) (.mul (.mul (.atom entry1360) .one) (.atom entry340))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry340)) (.mul (.mul (.atom entry1361) .one) (.atom entry340))) (.nat 2)), expr12011]
def expr12013 : Term Entry := (.div (.add expr11950 expr11949) (.nat 2))

#print axioms expr12013
end Erdos1020.Slice.Traces.Moments.Code
