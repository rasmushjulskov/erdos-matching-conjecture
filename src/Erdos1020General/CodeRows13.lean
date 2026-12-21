import Erdos1020General.CodeRows12

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr9313 : Term Entry := (.mul (.pow expr7851 2) (.atom entry416))
def traceBlocks2400 : List (Term Entry) := [
  (.div (.add expr9210 expr9210) (.nat 2)), (.div (.add (.add (.sub expr9213 expr9215) (.mul (.arg (.name .lo)) expr9219)) (.add (.sub expr9213 expr9223) (.mul (.arg (.name .lo)) expr9227))) (.nat 2)),
  (.div (.add expr9239 expr9239) (.nat 2)), expr341,
  expr346, expr350,
  (.div (.add expr9243 expr9243) (.nat 2)), (.div (.add expr9247 expr9247) (.nat 2)),
  (.div (.add expr9251 expr9251) (.nat 2)), (.div (.add expr9255 expr9255) (.nat 2)),
  (.div (.add expr9259 expr9259) (.nat 2)), (.div (.add (.sub (.mul (.arg (.name .hi)) expr9219) (.sub expr9213 expr9215)) (.sub (.mul (.arg (.name .hi)) expr9227) (.sub expr9213 expr9223))) (.nat 2)),
  (.div (.add expr9269 expr9269) (.nat 2)), (.div (.add expr9272 expr9272) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry368)) (.mul (.mul .one expr7851) (.atom entry368))) (.nat 2)), (.div (.add expr9282 expr9282) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry368)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9291 (.atom entry368)) (.mul expr9293 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9297 (.atom entry368)) (.mul expr9297 (.atom entry368))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry368)) (.mul (.mul .one (.atom entry416)) (.atom entry368))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry368)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9311 (.atom entry368)) (.mul expr9313 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry368)) (.mul expr1899 (.atom entry368))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry368)) (.mul (.mul .one (.atom entry1358)) (.atom entry368))) (.nat 2))]
def expr9324 : Term Entry := (.mul (.atom entry1358) expr7851)
def expr9326 : Term Entry := (.mul expr7851 (.atom entry1358))
def expr9330 : Term Entry := (.mul (.atom entry1358) (.pow expr7851 2))
def expr9332 : Term Entry := (.mul (.pow expr7851 2) (.atom entry1358))
def expr9349 : Term Entry := (.mul (.atom entry1353) expr7851)
def expr9351 : Term Entry := (.mul expr7851 (.atom entry1353))
def expr9355 : Term Entry := (.mul (.atom entry1353) (.pow expr7851 2))
def expr9357 : Term Entry := (.mul (.pow expr7851 2) (.atom entry1353))
def expr9361 : Term Entry := (.mul (.atom entry1353) (.atom entry416))
def expr9363 : Term Entry := (.mul (.atom entry416) (.atom entry1353))
def expr9367 : Term Entry := (.mul (.atom entry1353) (.atom entry1358))
def expr9369 : Term Entry := (.mul (.atom entry1358) (.atom entry1353))
def expr9373 : Term Entry := (.mul (.atom entry1353) (.atom entry1353))
def expr9383 : Term Entry := (.mul (.atom entry1360) expr7851)
def expr9385 : Term Entry := (.mul expr7851 (.atom entry1360))
def expr9389 : Term Entry := (.mul (.atom entry1360) (.pow expr7851 2))
def expr9391 : Term Entry := (.mul (.pow expr7851 2) (.atom entry1360))
def expr9395 : Term Entry := (.mul (.atom entry1360) (.atom entry416))
def expr9397 : Term Entry := (.mul (.atom entry416) (.atom entry1360))
def expr9401 : Term Entry := (.mul (.atom entry1360) (.atom entry1358))
def expr9403 : Term Entry := (.mul (.atom entry1358) (.atom entry1360))
def expr9407 : Term Entry := (.mul (.atom entry1360) (.atom entry1353))
def expr9409 : Term Entry := (.mul (.atom entry1353) (.atom entry1360))
def expr9413 : Term Entry := (.mul (.atom entry1360) (.atom entry1360))
def expr9423 : Term Entry := (.mul (.atom entry1361) expr7851)
def expr9425 : Term Entry := (.mul expr7851 (.atom entry1361))
def expr9429 : Term Entry := (.mul (.atom entry1361) (.pow expr7851 2))
def expr9431 : Term Entry := (.mul (.pow expr7851 2) (.atom entry1361))
def expr9435 : Term Entry := (.mul (.atom entry1361) (.atom entry416))
def expr9437 : Term Entry := (.mul (.atom entry416) (.atom entry1361))
def expr9441 : Term Entry := (.mul (.atom entry1361) (.atom entry1358))
def expr9443 : Term Entry := (.mul (.atom entry1358) (.atom entry1361))
def expr9447 : Term Entry := (.mul (.atom entry1361) (.atom entry1353))
def expr9449 : Term Entry := (.mul (.atom entry1353) (.atom entry1361))
def expr9453 : Term Entry := (.mul (.atom entry1361) (.atom entry1360))
def expr9455 : Term Entry := (.mul (.atom entry1360) (.atom entry1361))
def traceBlocks2424 : List (Term Entry) := [
  (.div (.add (.mul expr9324 (.atom entry368)) (.mul expr9326 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9330 (.atom entry368)) (.mul expr9332 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry368)) (.mul expr1943 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry368)) (.mul expr1947 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry368)) (.mul (.mul .one (.atom entry1353)) (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9349 (.atom entry368)) (.mul expr9351 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9355 (.atom entry368)) (.mul expr9357 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9361 (.atom entry368)) (.mul expr9363 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9367 (.atom entry368)) (.mul expr9369 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9373 (.atom entry368)) (.mul expr9373 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry368)) (.mul (.mul .one (.atom entry1360)) (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry368)) (.mul expr9385 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9389 (.atom entry368)) (.mul expr9391 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9395 (.atom entry368)) (.mul expr9397 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9401 (.atom entry368)) (.mul expr9403 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9407 (.atom entry368)) (.mul expr9409 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry368)) (.mul expr9413 (.atom entry368))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry368)) (.mul (.mul .one (.atom entry1361)) (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry368)) (.mul expr9425 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9429 (.atom entry368)) (.mul expr9431 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9435 (.atom entry368)) (.mul expr9437 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9441 (.atom entry368)) (.mul expr9443 (.atom entry368))) (.nat 2)),
  (.div (.add (.mul expr9447 (.atom entry368)) (.mul expr9449 (.atom entry368))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry368)) (.mul expr9455 (.atom entry368))) (.nat 2))]
def expr9459 : Term Entry := (.mul (.atom entry1361) (.atom entry1361))
def expr9464 : Term Entry := (.mul (.mul .one .one) (.atom entry363))
def expr9467 : Term Entry := (.mul (.mul .one expr7851) (.atom entry363))
def expr9468 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry363))
def expr9496 : Term Entry := (.mul (.mul .one .one) (.atom entry361))
def expr9498 : Term Entry := (.div (.add expr9496 expr9496) (.nat 2))
def expr9501 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry363))
def expr9528 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry361))
def expr9529 : Term Entry := (.mul (.mul .one expr7851) (.atom entry361))
def expr9532 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry361))
def expr9536 : Term Entry := (.mul (.mul .one .one) (.atom entry367))
def traceBlocks2448 : List (Term Entry) := [
  (.div (.add (.mul expr9459 (.atom entry368)) (.mul expr9459 (.atom entry368))) (.nat 2)), (.div (.add expr9464 expr9464) (.nat 2)),
  (.div (.add expr9467 expr9468) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry363)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry363))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry363)) (.mul (.mul (.atom entry416) .one) (.atom entry363))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry363)) (.mul (.mul (.atom entry1358) .one) (.atom entry363))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry363)) (.mul (.mul (.atom entry1353) .one) (.atom entry363))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry363)) (.mul (.mul (.atom entry1360) .one) (.atom entry363))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry363)) (.mul (.mul (.atom entry1361) .one) (.atom entry363))) (.nat 2)), expr9498,
  (.div (.add expr9468 expr9467) (.nat 2)), (.div (.add expr9501 expr9501) (.nat 2)),
  (.div (.add (.mul expr9293 (.atom entry363)) (.mul expr9291 (.atom entry363))) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry363)) (.mul (.mul (.atom entry416) expr7851) (.atom entry363))) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry363)) (.mul expr9324 (.atom entry363))) (.nat 2)), (.div (.add (.mul expr9351 (.atom entry363)) (.mul expr9349 (.atom entry363))) (.nat 2)),
  (.div (.add (.mul expr9385 (.atom entry363)) (.mul expr9383 (.atom entry363))) (.nat 2)), (.div (.add (.mul expr9425 (.atom entry363)) (.mul expr9423 (.atom entry363))) (.nat 2)),
  (.div (.add expr9528 expr9529) (.nat 2)), (.div (.add expr9532 expr9532) (.nat 2)),
  (.div (.add expr9536 expr9536) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry367)) (.mul (.mul expr7851 .one) (.atom entry367))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry367)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry367))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry367)) (.mul (.mul (.atom entry416) .one) (.atom entry367))) (.nat 2))]
def expr9578 : Term Entry := (.mul (.mul .one .one) (.atom entry366))
def expr9608 : Term Entry := (.mul (.mul .one .one) (.atom entry359))
def expr9622 : Term Entry := (.mul (.mul .one .one) (.atom entry358))
def expr9625 : Term Entry := (.mul (.mul .one .one) (.atom entry357))
def expr9627 : Term Entry := (.div (.add expr9625 expr9625) (.nat 2))
def expr9628 : Term Entry := (.mul (.mul .one expr7851) (.atom entry357))
def expr9629 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry357))
def expr9636 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry357))
def expr9637 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry357))
def expr9640 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry357))
def expr9641 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry357))
def traceBlocks2472 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry367)) (.mul (.mul (.atom entry1358) .one) (.atom entry367))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry367)) (.mul (.mul (.atom entry1353) .one) (.atom entry367))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry367)) (.mul (.mul (.atom entry1360) .one) (.atom entry367))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry367)) (.mul (.mul (.atom entry1361) .one) (.atom entry367))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry365)) (.mul (.mul .one .one) (.atom entry362))) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry365)) (.mul (.mul expr7851 .one) (.atom entry362))) (.nat 2)),
  (.div (.add expr9578 expr9578) (.nat 2)), expr9498,
  (.div (.add expr9529 expr9528) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry361)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry361))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry361)) (.mul (.mul (.atom entry416) .one) (.atom entry361))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry361)) (.mul (.mul (.atom entry1358) .one) (.atom entry361))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry361)) (.mul (.mul (.atom entry1353) .one) (.atom entry361))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry361)) (.mul (.mul (.atom entry1360) .one) (.atom entry361))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry361)) (.mul (.mul (.atom entry1361) .one) (.atom entry361))) (.nat 2)), (.div (.add expr9608 expr9608) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry359)) (.mul (.mul expr7851 .one) (.atom entry359))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry360)) (.mul (.mul .one .one) (.atom entry364))) (.nat 2)),
  (.div (.add expr9622 expr9622) (.nat 2)), expr9627,
  (.div (.add expr9628 expr9629) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry357)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry357))) (.nat 2)),
  (.div (.add expr9636 expr9637) (.nat 2)), (.div (.add expr9640 expr9641) (.nat 2))]
def expr9648 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry357))
def expr9649 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry357))
def expr9652 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry357))
def expr9653 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry357))
def expr9657 : Term Entry := (.mul (.mul .one .one) (.atom entry355))
def expr9659 : Term Entry := (.div (.add expr9657 expr9657) (.nat 2))
def expr9663 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry355)) (.mul (.mul expr7851 .one) (.atom entry355))) (.nat 2))
def expr9665 : Term Entry := (.mul (.mul .one .one) (.atom entry356))
def expr9669 : Term Entry := (.mul (.mul .one .one) (.atom entry354))
def expr9671 : Term Entry := (.div (.add expr9669 expr9669) (.nat 2))
def expr9673 : Term Entry := (.mul (.mul .one .one) (.atom entry372))
def expr9677 : Term Entry := (.mul (.mul .one .one) (.atom entry353))
def expr9709 : Term Entry := (.mul (.mul .one .one) (.atom entry351))
def expr9717 : Term Entry := (.mul (.mul .one .one) (.atom entry352))
def expr9721 : Term Entry := (.mul (.mul .one .one) (.atom entry350))
def expr9731 : Term Entry := (.mul (.mul .one .one) (.atom entry369))
def traceBlocks2496 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry357)) (.mul (.mul (.atom entry1353) .one) (.atom entry357))) (.nat 2)), (.div (.add expr9648 expr9649) (.nat 2)),
  (.div (.add expr9652 expr9653) (.nat 2)), expr9659,
  expr9663, (.div (.add expr9665 expr9665) (.nat 2)),
  expr9671, (.div (.add expr9673 expr9673) (.nat 2)),
  (.div (.add expr9677 expr9677) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry353)) (.mul (.mul expr7851 .one) (.atom entry353))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry353)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry353))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry353)) (.mul (.mul (.atom entry416) .one) (.atom entry353))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry353)) (.mul (.mul (.atom entry1358) .one) (.atom entry353))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry353)) (.mul (.mul (.atom entry1353) .one) (.atom entry353))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry353)) (.mul (.mul (.atom entry1360) .one) (.atom entry353))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry353)) (.mul (.mul (.atom entry1361) .one) (.atom entry353))) (.nat 2)),
  (.div (.add expr9709 expr9709) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry351)) (.mul (.mul expr7851 .one) (.atom entry351))) (.nat 2)),
  (.div (.add expr9717 expr9717) (.nat 2)), (.div (.add expr9721 expr9721) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry370)) (.mul (.mul .one .one) (.atom entry371))) (.nat 2)), (.div (.add expr9731 expr9731) (.nat 2)),
  expr9627, (.div (.add expr9629 expr9628) (.nat 2))]
def expr9736 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry357))
def traceBlocks2520 : List (Term Entry) := [
  (.div (.add expr9736 expr9736) (.nat 2)), (.div (.add expr9637 expr9636) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry357)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry357))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry357)) (.mul expr1899 (.atom entry357))) (.nat 2)),
  (.div (.add expr9641 expr9640) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry357)) (.mul expr9326 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry357)) (.mul expr1943 (.atom entry357))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry357)) (.mul expr1947 (.atom entry357))) (.nat 2)),
  (.div (.add expr9649 expr9648) (.nat 2)), (.div (.add (.mul expr9383 (.atom entry357)) (.mul expr9385 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry357)) (.mul expr9397 (.atom entry357))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry357)) (.mul expr9403 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr9413 (.atom entry357)) (.mul expr9413 (.atom entry357))) (.nat 2)), (.div (.add expr9653 expr9652) (.nat 2)),
  (.div (.add (.mul expr9423 (.atom entry357)) (.mul expr9425 (.atom entry357))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry357)) (.mul expr9437 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry357)) (.mul expr9443 (.atom entry357))) (.nat 2)), (.div (.add (.mul expr9453 (.atom entry357)) (.mul expr9455 (.atom entry357))) (.nat 2)),
  (.div (.add (.mul expr9459 (.atom entry357)) (.mul expr9459 (.atom entry357))) (.nat 2)), expr9659,
  expr9663, (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry355)) (.mul (.mul (.atom entry416) .one) (.atom entry355))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry355)) (.mul (.mul (.atom entry1358) .one) (.atom entry355))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry355)) (.mul (.mul (.atom entry1360) .one) (.atom entry355))) (.nat 2))]
def expr9815 : Term Entry := (.mul (.mul .one .one) (.atom entry391))
def expr9822 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry391))
def traceBlocks2544 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry355)) (.mul (.mul (.atom entry1361) .one) (.atom entry355))) (.nat 2)), expr9671,
  (.div (.add expr9815 expr9815) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry391)) (.mul (.mul .one expr7851) (.atom entry391))) (.nat 2)),
  (.div (.add expr9822 expr9822) (.nat 2)), (.div (.add (.mul (.mul (.pow expr7851 2) .one) (.atom entry391)) (.mul (.mul .one (.pow expr7851 2)) (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9291 (.atom entry391)) (.mul expr9293 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9297 (.atom entry391)) (.mul expr9297 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry391)) (.mul (.mul .one (.atom entry416)) (.atom entry391))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) expr7851) (.atom entry391)) (.mul (.mul expr7851 (.atom entry416)) (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9311 (.atom entry391)) (.mul expr9313 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry391)) (.mul expr1899 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry391)) (.mul (.mul .one (.atom entry1358)) (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9324 (.atom entry391)) (.mul expr9326 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9330 (.atom entry391)) (.mul expr9332 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry391)) (.mul expr1943 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry391)) (.mul expr1947 (.atom entry391))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1353) .one) (.atom entry391)) (.mul (.mul .one (.atom entry1353)) (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9349 (.atom entry391)) (.mul expr9351 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9355 (.atom entry391)) (.mul expr9357 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9361 (.atom entry391)) (.mul expr9363 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9367 (.atom entry391)) (.mul expr9369 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9373 (.atom entry391)) (.mul expr9373 (.atom entry391))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1360) .one) (.atom entry391)) (.mul (.mul .one (.atom entry1360)) (.atom entry391))) (.nat 2))]
def expr9952 : Term Entry := (.mul (.mul .one .one) (.atom entry386))
def expr9955 : Term Entry := (.mul (.mul .one expr7851) (.atom entry386))
def expr9956 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry386))
def expr9984 : Term Entry := (.mul (.mul .one .one) (.atom entry384))
def expr9986 : Term Entry := (.div (.add expr9984 expr9984) (.nat 2))
def traceBlocks2568 : List (Term Entry) := [
  (.div (.add (.mul expr9383 (.atom entry391)) (.mul expr9385 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9389 (.atom entry391)) (.mul expr9391 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9395 (.atom entry391)) (.mul expr9397 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9401 (.atom entry391)) (.mul expr9403 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9407 (.atom entry391)) (.mul expr9409 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9413 (.atom entry391)) (.mul expr9413 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1361) .one) (.atom entry391)) (.mul (.mul .one (.atom entry1361)) (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9423 (.atom entry391)) (.mul expr9425 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9429 (.atom entry391)) (.mul expr9431 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9435 (.atom entry391)) (.mul expr9437 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9441 (.atom entry391)) (.mul expr9443 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9447 (.atom entry391)) (.mul expr9449 (.atom entry391))) (.nat 2)),
  (.div (.add (.mul expr9453 (.atom entry391)) (.mul expr9455 (.atom entry391))) (.nat 2)), (.div (.add (.mul expr9459 (.atom entry391)) (.mul expr9459 (.atom entry391))) (.nat 2)),
  (.div (.add expr9952 expr9952) (.nat 2)), (.div (.add expr9955 expr9956) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry386)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry386))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry386)) (.mul (.mul (.atom entry416) .one) (.atom entry386))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry386)) (.mul (.mul (.atom entry1358) .one) (.atom entry386))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry386)) (.mul (.mul (.atom entry1353) .one) (.atom entry386))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry386)) (.mul (.mul (.atom entry1360) .one) (.atom entry386))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry386)) (.mul (.mul (.atom entry1361) .one) (.atom entry386))) (.nat 2)),
  expr9986, (.div (.add expr9956 expr9955) (.nat 2))]
def expr9989 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry386))
def expr10016 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry384))
def expr10017 : Term Entry := (.mul (.mul .one expr7851) (.atom entry384))
def expr10020 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry384))
def expr10024 : Term Entry := (.mul (.mul .one .one) (.atom entry390))
def expr10066 : Term Entry := (.mul (.mul .one .one) (.atom entry389))
def traceBlocks2592 : List (Term Entry) := [
  (.div (.add expr9989 expr9989) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry386)) (.mul expr9291 (.atom entry386))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry386)) (.mul (.mul (.atom entry416) expr7851) (.atom entry386))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry386)) (.mul expr9324 (.atom entry386))) (.nat 2)),
  (.div (.add (.mul expr9351 (.atom entry386)) (.mul expr9349 (.atom entry386))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry386)) (.mul expr9383 (.atom entry386))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry386)) (.mul expr9423 (.atom entry386))) (.nat 2)), (.div (.add expr10016 expr10017) (.nat 2)),
  (.div (.add expr10020 expr10020) (.nat 2)), (.div (.add expr10024 expr10024) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry390)) (.mul (.mul expr7851 .one) (.atom entry390))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry390)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry390))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry390)) (.mul (.mul (.atom entry416) .one) (.atom entry390))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry390)) (.mul (.mul (.atom entry1358) .one) (.atom entry390))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry390)) (.mul (.mul (.atom entry1353) .one) (.atom entry390))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry390)) (.mul (.mul (.atom entry1360) .one) (.atom entry390))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry390)) (.mul (.mul (.atom entry1361) .one) (.atom entry390))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry388)) (.mul (.mul .one .one) (.atom entry385))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry388)) (.mul (.mul expr7851 .one) (.atom entry385))) (.nat 2)), (.div (.add expr10066 expr10066) (.nat 2)),
  expr9986, (.div (.add expr10017 expr10016) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry384)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry384))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry384)) (.mul (.mul (.atom entry416) .one) (.atom entry384))) (.nat 2))]
def expr10096 : Term Entry := (.mul (.mul .one .one) (.atom entry382))
def expr10110 : Term Entry := (.mul (.mul .one .one) (.atom entry381))
def expr10113 : Term Entry := (.mul (.mul .one .one) (.atom entry380))
def expr10115 : Term Entry := (.div (.add expr10113 expr10113) (.nat 2))
def expr10116 : Term Entry := (.mul (.mul .one expr7851) (.atom entry380))
def expr10117 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry380))
def expr10124 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry380))
def expr10125 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry380))
def expr10128 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry380))
def expr10129 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry380))
def expr10136 : Term Entry := (.mul (.mul .one (.atom entry1360)) (.atom entry380))
def expr10137 : Term Entry := (.mul (.mul (.atom entry1360) .one) (.atom entry380))
def expr10140 : Term Entry := (.mul (.mul .one (.atom entry1361)) (.atom entry380))
def expr10141 : Term Entry := (.mul (.mul (.atom entry1361) .one) (.atom entry380))
def expr10145 : Term Entry := (.mul (.mul .one .one) (.atom entry378))
def expr10147 : Term Entry := (.div (.add expr10145 expr10145) (.nat 2))

#print axioms expr10147
end Erdos1020.Slice.Traces.Moments.Code
