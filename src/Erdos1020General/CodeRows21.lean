import Erdos1020General.CodeRows20

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr17200 : Term Entry := (.mul (.mul .one .one) (.atom entry255))
def expr17230 : Term Entry := (.mul (.mul .one .one) (.atom entry248))
def expr17244 : Term Entry := (.mul (.mul .one .one) (.atom entry247))
def expr17248 : Term Entry := (.mul (.mul .one .one) (.atom entry245))
def traceBlocks4296 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry256)) (.mul (.mul (.atom entry1361) .one) (.atom entry256))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry254)) (.mul (.mul .one .one) (.atom entry251))) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry254)) (.mul (.mul expr7851 .one) (.atom entry251))) (.nat 2)), (.div (.add expr17200 expr17200) (.nat 2)),
  expr17121, (.div (.add expr17152 expr17151) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry250)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry250))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry250)) (.mul (.mul (.atom entry416) .one) (.atom entry250))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry250)) (.mul (.mul (.atom entry1358) .one) (.atom entry250))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry250)) (.mul (.mul (.atom entry1353) .one) (.atom entry250))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry250)) (.mul (.mul (.atom entry1360) .one) (.atom entry250))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry250)) (.mul (.mul (.atom entry1361) .one) (.atom entry250))) (.nat 2)),
  (.div (.add expr17230 expr17230) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry248)) (.mul (.mul expr7851 .one) (.atom entry248))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry249)) (.mul (.mul .one .one) (.atom entry253))) (.nat 2)), (.div (.add expr17244 expr17244) (.nat 2)),
  (.div (.add expr17248 expr17248) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry245)) (.mul (.mul expr7851 .one) (.atom entry245))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry245)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry245))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry245)) (.mul (.mul (.atom entry416) .one) (.atom entry245))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry245)) (.mul (.mul (.atom entry1358) .one) (.atom entry245))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry245)) (.mul (.mul (.atom entry1353) .one) (.atom entry245))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry245)) (.mul (.mul (.atom entry1360) .one) (.atom entry245))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry245)) (.mul (.mul (.atom entry1361) .one) (.atom entry245))) (.nat 2))]
def expr17280 : Term Entry := (.mul (.mul .one .one) (.atom entry243))
def expr17288 : Term Entry := (.mul (.mul .one .one) (.atom entry244))
def expr17292 : Term Entry := (.mul (.mul .one .one) (.atom entry242))
def expr17296 : Term Entry := (.mul (.mul .one .one) (.atom entry263))
def expr17300 : Term Entry := (.mul (.mul .one .one) (.atom entry241))
def expr17332 : Term Entry := (.mul (.mul .one .one) (.atom entry239))
def expr17340 : Term Entry := (.mul (.mul .one .one) (.atom entry240))
def expr17344 : Term Entry := (.mul (.mul .one .one) (.atom entry238))
def expr17354 : Term Entry := (.mul (.mul .one .one) (.atom entry260))
def expr17357 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry274))
def expr17358 : Term Entry := (.mul (.mul .one expr7851) (.atom entry274))
def expr17361 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry274))
def traceBlocks4320 : List (Term Entry) := [
  (.div (.add expr17280 expr17280) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) (.atom entry243)) (.mul (.mul expr7851 .one) (.atom entry243))) (.nat 2)),
  (.div (.add expr17288 expr17288) (.nat 2)), (.div (.add expr17292 expr17292) (.nat 2)),
  (.div (.add expr17296 expr17296) (.nat 2)), (.div (.add expr17300 expr17300) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry241)) (.mul (.mul expr7851 .one) (.atom entry241))) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry241)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry241))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry241)) (.mul (.mul (.atom entry416) .one) (.atom entry241))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry241)) (.mul (.mul (.atom entry1358) .one) (.atom entry241))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry241)) (.mul (.mul (.atom entry1353) .one) (.atom entry241))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry241)) (.mul (.mul (.atom entry1360) .one) (.atom entry241))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry241)) (.mul (.mul (.atom entry1361) .one) (.atom entry241))) (.nat 2)), (.div (.add expr17332 expr17332) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry239)) (.mul (.mul expr7851 .one) (.atom entry239))) (.nat 2)), (.div (.add expr17340 expr17340) (.nat 2)),
  (.div (.add expr17344 expr17344) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry261)) (.mul (.mul .one .one) (.atom entry262))) (.nat 2)),
  (.div (.add expr17354 expr17354) (.nat 2)), (.div (.add expr17357 expr17358) (.nat 2)),
  (.div (.add expr17361 expr17361) (.nat 2)), (.div (.add (.mul expr9293 (.atom entry274)) (.mul expr9291 (.atom entry274))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 (.atom entry416)) (.atom entry274)) (.mul (.mul (.atom entry416) expr7851) (.atom entry274))) (.nat 2)), (.div (.add (.mul expr9326 (.atom entry274)) (.mul expr9324 (.atom entry274))) (.nat 2))]
def expr17389 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry271))
def expr17390 : Term Entry := (.mul (.mul .one expr7851) (.atom entry271))
def expr17393 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry271))
def expr17402 : Term Entry := (.mul (.mul expr7851 .one) (.atom entry269))
def expr17403 : Term Entry := (.mul (.mul .one expr7851) (.atom entry269))
def expr17416 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry280))
def expr17419 : Term Entry := (.mul (.mul .one .one) (.atom entry274))
def expr17448 : Term Entry := (.mul (.mul .one .one) (.atom entry271))
def expr17450 : Term Entry := (.div (.add expr17448 expr17448) (.nat 2))
def expr17452 : Term Entry := (.div (.add expr17390 expr17389) (.nat 2))
def expr17453 : Term Entry := (.mul (.mul .one .one) (.atom entry273))
def expr17456 : Term Entry := (.mul (.mul .one .one) (.atom entry269))
def expr17458 : Term Entry := (.div (.add expr17456 expr17456) (.nat 2))
def expr17459 : Term Entry := (.mul (.mul .one .one) (.atom entry267))
def expr17462 : Term Entry := (.mul (.mul .one .one) (.atom entry265))
def traceBlocks4344 : List (Term Entry) := [
  (.div (.add (.mul expr9351 (.atom entry274)) (.mul expr9349 (.atom entry274))) (.nat 2)), (.div (.add (.mul expr9385 (.atom entry274)) (.mul expr9383 (.atom entry274))) (.nat 2)),
  (.div (.add (.mul expr9425 (.atom entry274)) (.mul expr9423 (.atom entry274))) (.nat 2)), (.div (.add expr17389 expr17390) (.nat 2)),
  (.div (.add expr17393 expr17393) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry273)) (.mul (.mul .one expr7851) (.atom entry273))) (.nat 2)),
  (.div (.add expr17402 expr17403) (.nat 2)), (.div (.add (.mul (.mul expr7851 .one) (.atom entry267)) (.mul (.mul .one expr7851) (.atom entry267))) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) (.atom entry265)) (.mul (.mul .one expr7851) (.atom entry265))) (.nat 2)), (.div (.add expr17416 expr17416) (.nat 2)),
  (.div (.add expr17419 expr17419) (.nat 2)), (.div (.add expr17358 expr17357) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry274)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry274))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry274)) (.mul (.mul (.atom entry416) .one) (.atom entry274))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry274)) (.mul (.mul (.atom entry1358) .one) (.atom entry274))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry274)) (.mul (.mul (.atom entry1353) .one) (.atom entry274))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry274)) (.mul (.mul (.atom entry1360) .one) (.atom entry274))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry274)) (.mul (.mul (.atom entry1361) .one) (.atom entry274))) (.nat 2)),
  expr17450, expr17452,
  (.div (.add expr17453 expr17453) (.nat 2)), expr17458,
  (.div (.add expr17459 expr17459) (.nat 2)), (.div (.add expr17462 expr17462) (.nat 2))]
def expr17468 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry280)) (.mul (.mul expr7851 .one) (.atom entry280))) (.nat 2))
def expr17469 : Term Entry := (.mul (.mul .one .one) (.atom entry280))
def expr17471 : Term Entry := (.div (.add expr17469 expr17469) (.nat 2))
def expr17497 : Term Entry := (.mul (.mul .one .one) (.atom entry278))
def expr17499 : Term Entry := (.div (.add expr17497 expr17497) (.nat 2))
def expr17503 : Term Entry := (.div (.add (.mul (.mul .one expr7851) (.atom entry278)) (.mul (.mul expr7851 .one) (.atom entry278))) (.nat 2))
def expr17505 : Term Entry := (.mul (.mul .one .one) (.atom entry279))
def expr17509 : Term Entry := (.mul (.mul .one .one) (.atom entry277))
def expr17511 : Term Entry := (.div (.add expr17509 expr17509) (.nat 2))
def expr17513 : Term Entry := (.mul (.mul .one .one) (.atom entry276))
def expr17517 : Term Entry := (.mul (.mul .one .one) (.atom entry275))
def expr17524 : Term Entry := (.mul (.mul .one .one) (.atom entry282))
def expr17527 : Term Entry := (.mul (.mul .one .one) (.atom entry283))
def traceBlocks4368 : List (Term Entry) := [
  expr17468, expr17471,
  expr17471, expr17468,
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry280)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry280))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry280)) (.mul (.mul (.atom entry416) .one) (.atom entry280))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry280)) (.mul (.mul (.atom entry1358) .one) (.atom entry280))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry280)) (.mul (.mul (.atom entry1353) .one) (.atom entry280))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry280)) (.mul (.mul (.atom entry1360) .one) (.atom entry280))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry280)) (.mul (.mul (.atom entry1361) .one) (.atom entry280))) (.nat 2)),
  expr17499, expr17503,
  (.div (.add expr17505 expr17505) (.nat 2)), expr17511,
  (.div (.add expr17513 expr17513) (.nat 2)), (.div (.add expr17517 expr17517) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) (.atom entry282)) (.mul (.mul expr7851 .one) (.atom entry282))) (.nat 2)), (.div (.add expr17524 expr17524) (.nat 2)),
  (.div (.add expr17527 expr17527) (.nat 2)), expr17450,
  expr17452, (.div (.add (.mul (.mul .one (.pow expr7851 2)) (.atom entry271)) (.mul (.mul (.pow expr7851 2) .one) (.atom entry271))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry271)) (.mul (.mul (.atom entry416) .one) (.atom entry271))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry271)) (.mul (.mul (.atom entry1358) .one) (.atom entry271))) (.nat 2))]
def expr17563 : Term Entry := (.mul (.mul .one .one) (.atom entry268))
def expr17567 : Term Entry := (.mul (.mul .one .one) (.atom entry266))
def expr17571 : Term Entry := (.mul (.mul .one .one) (.atom entry264))
def expr17575 : Term Entry := (.mul (.mul .one .one) (.atom entry281))
def expr17581 : Term Entry := (.sub (.sub (.atom entry1004) (.mul (.arg (.name .E)) (.atom entry233))) (.mul (.arg (.name .T1)) (.atom entry259)))
def expr17582 : Term Entry := (.mul (.mul .one .one) expr17581)
def expr17589 : Term Entry := (.mul (.mul expr7851 expr7851) expr17581)
def traceBlocks4392 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) (.atom entry271)) (.mul (.mul (.atom entry1353) .one) (.atom entry271))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) (.atom entry271)) (.mul (.mul (.atom entry1360) .one) (.atom entry271))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) (.atom entry271)) (.mul (.mul (.atom entry1361) .one) (.atom entry271))) (.nat 2)), expr17458,
  (.div (.add expr17403 expr17402) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry270)) (.mul (.mul .one .one) (.atom entry272))) (.nat 2)),
  (.div (.add expr17563 expr17563) (.nat 2)), (.div (.add expr17567 expr17567) (.nat 2)),
  (.div (.add expr17571 expr17571) (.nat 2)), expr17503,
  expr17499, (.div (.add expr17575 expr17575) (.nat 2)),
  expr17511, (.div (.add expr17582 expr17582) (.nat 2)),
  (.div (.add (.mul (.mul expr7851 .one) expr17581) (.mul (.mul .one expr7851) expr17581)) (.nat 2)), (.div (.add expr17589 expr17589) (.nat 2)),
  (.div (.add (.mul (.mul (.pow expr7851 2) .one) expr17581) (.mul (.mul .one (.pow expr7851 2)) expr17581)) (.nat 2)), (.div (.add (.mul expr9291 expr17581) (.mul expr9293 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9297 expr17581) (.mul expr9297 expr17581)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) expr17581) (.mul (.mul .one (.atom entry416)) expr17581)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) expr7851) expr17581) (.mul (.mul expr7851 (.atom entry416)) expr17581)) (.nat 2)), (.div (.add (.mul expr9311 expr17581) (.mul expr9313 expr17581)) (.nat 2)),
  (.div (.add (.mul expr1899 expr17581) (.mul expr1899 expr17581)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) expr17581) (.mul (.mul .one (.atom entry1358)) expr17581)) (.nat 2))]
def traceBlocks4416 : List (Term Entry) := [
  (.div (.add (.mul expr9324 expr17581) (.mul expr9326 expr17581)) (.nat 2)), (.div (.add (.mul expr9330 expr17581) (.mul expr9332 expr17581)) (.nat 2)),
  (.div (.add (.mul expr1941 expr17581) (.mul expr1943 expr17581)) (.nat 2)), (.div (.add (.mul expr1947 expr17581) (.mul expr1947 expr17581)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1353) .one) expr17581) (.mul (.mul .one (.atom entry1353)) expr17581)) (.nat 2)), (.div (.add (.mul expr9349 expr17581) (.mul expr9351 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9355 expr17581) (.mul expr9357 expr17581)) (.nat 2)), (.div (.add (.mul expr9361 expr17581) (.mul expr9363 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9367 expr17581) (.mul expr9369 expr17581)) (.nat 2)), (.div (.add (.mul expr9373 expr17581) (.mul expr9373 expr17581)) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1360) .one) expr17581) (.mul (.mul .one (.atom entry1360)) expr17581)) (.nat 2)), (.div (.add (.mul expr9383 expr17581) (.mul expr9385 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9389 expr17581) (.mul expr9391 expr17581)) (.nat 2)), (.div (.add (.mul expr9395 expr17581) (.mul expr9397 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9401 expr17581) (.mul expr9403 expr17581)) (.nat 2)), (.div (.add (.mul expr9407 expr17581) (.mul expr9409 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9413 expr17581) (.mul expr9413 expr17581)) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1361) .one) expr17581) (.mul (.mul .one (.atom entry1361)) expr17581)) (.nat 2)),
  (.div (.add (.mul expr9423 expr17581) (.mul expr9425 expr17581)) (.nat 2)), (.div (.add (.mul expr9429 expr17581) (.mul expr9431 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9435 expr17581) (.mul expr9437 expr17581)) (.nat 2)), (.div (.add (.mul expr9441 expr17581) (.mul expr9443 expr17581)) (.nat 2)),
  (.div (.add (.mul expr9447 expr17581) (.mul expr9449 expr17581)) (.nat 2)), (.div (.add (.mul expr9453 expr17581) (.mul expr9455 expr17581)) (.nat 2))]
def expr17721 : Term Entry := (.sub (.sub (.atom entry957) (.mul (.arg (.name .E)) (.atom entry228))) (.mul (.arg (.name .T1)) (.atom entry252)))
def expr17722 : Term Entry := (.mul (.mul .one .one) expr17721)
def expr17725 : Term Entry := (.mul (.mul .one expr7851) expr17721)
def expr17726 : Term Entry := (.mul (.mul expr7851 .one) expr17721)
def expr17756 : Term Entry := (.sub (.sub (.atom entry931) (.mul (.arg (.name .E)) (.atom entry226))) (.mul (.arg (.name .T1)) (.atom entry250)))
def expr17757 : Term Entry := (.mul (.mul .one .one) expr17756)
def expr17759 : Term Entry := (.div (.add expr17757 expr17757) (.nat 2))
def expr17762 : Term Entry := (.mul (.mul expr7851 expr7851) expr17721)
def expr17789 : Term Entry := (.mul (.mul expr7851 .one) expr17756)
def expr17790 : Term Entry := (.mul (.mul .one expr7851) expr17756)
def expr17793 : Term Entry := (.mul (.mul expr7851 expr7851) expr17756)
def expr17799 : Term Entry := (.sub (.sub (.atom entry979) (.mul (.arg (.name .E)) (.atom entry232))) (.mul (.arg (.name .T1)) (.atom entry256)))
def expr17800 : Term Entry := (.mul (.mul .one .one) expr17799)
def traceBlocks4440 : List (Term Entry) := [
  (.div (.add (.mul expr9459 expr17581) (.mul expr9459 expr17581)) (.nat 2)), (.div (.add expr17722 expr17722) (.nat 2)),
  (.div (.add expr17725 expr17726) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17721) (.mul (.mul (.pow expr7851 2) .one) expr17721)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr17721) (.mul (.mul (.atom entry416) .one) expr17721)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr17721) (.mul (.mul (.atom entry1358) .one) expr17721)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr17721) (.mul (.mul (.atom entry1353) .one) expr17721)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr17721) (.mul (.mul (.atom entry1360) .one) expr17721)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr17721) (.mul (.mul (.atom entry1361) .one) expr17721)) (.nat 2)), expr17759,
  (.div (.add expr17726 expr17725) (.nat 2)), (.div (.add expr17762 expr17762) (.nat 2)),
  (.div (.add (.mul expr9293 expr17721) (.mul expr9291 expr17721)) (.nat 2)), (.div (.add (.mul (.mul expr7851 (.atom entry416)) expr17721) (.mul (.mul (.atom entry416) expr7851) expr17721)) (.nat 2)),
  (.div (.add (.mul expr9326 expr17721) (.mul expr9324 expr17721)) (.nat 2)), (.div (.add (.mul expr9351 expr17721) (.mul expr9349 expr17721)) (.nat 2)),
  (.div (.add (.mul expr9385 expr17721) (.mul expr9383 expr17721)) (.nat 2)), (.div (.add (.mul expr9425 expr17721) (.mul expr9423 expr17721)) (.nat 2)),
  (.div (.add expr17789 expr17790) (.nat 2)), (.div (.add expr17793 expr17793) (.nat 2)),
  (.div (.add expr17800 expr17800) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr17799) (.mul (.mul expr7851 .one) expr17799)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17799) (.mul (.mul (.pow expr7851 2) .one) expr17799)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr17799) (.mul (.mul (.atom entry416) .one) expr17799)) (.nat 2))]
def expr17834 : Term Entry := (.sub (.sub (.atom entry964) (.mul (.arg (.name .E)) (.atom entry230))) (.mul (.arg (.name .T1)) (.atom entry254)))
def expr17839 : Term Entry := (.sub (.sub (.atom entry943) (.mul (.arg (.name .E)) (.atom entry227))) (.mul (.arg (.name .T1)) (.atom entry251)))
def expr17851 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry976) (.mul (.arg (.name .E)) (.atom entry231))) (.mul (.arg (.name .T1)) (.atom entry255))))
def expr17883 : Term Entry := (.sub (.sub (.atom entry916) (.mul (.arg (.name .E)) (.atom entry224))) (.mul (.arg (.name .T1)) (.atom entry248)))
def expr17884 : Term Entry := (.mul (.mul .one .one) expr17883)
def expr17907 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry911) (.mul (.arg (.name .E)) (.atom entry223))) (.mul (.arg (.name .T1)) (.atom entry247))))
def expr17913 : Term Entry := (.sub (.sub (.atom entry899) (.mul (.arg (.name .E)) (.atom entry222))) (.mul (.arg (.name .T1)) (.atom entry245)))
def expr17914 : Term Entry := (.mul (.mul .one .one) expr17913)
def traceBlocks4464 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr17799) (.mul (.mul (.atom entry1358) .one) expr17799)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr17799) (.mul (.mul (.atom entry1353) .one) expr17799)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr17799) (.mul (.mul (.atom entry1360) .one) expr17799)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr17799) (.mul (.mul (.atom entry1361) .one) expr17799)) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) expr17834) (.mul (.mul .one .one) expr17839)) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr17834) (.mul (.mul expr7851 .one) expr17839)) (.nat 2)),
  (.div (.add expr17851 expr17851) (.nat 2)), expr17759,
  (.div (.add expr17790 expr17789) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17756) (.mul (.mul (.pow expr7851 2) .one) expr17756)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr17756) (.mul (.mul (.atom entry416) .one) expr17756)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr17756) (.mul (.mul (.atom entry1358) .one) expr17756)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr17756) (.mul (.mul (.atom entry1353) .one) expr17756)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr17756) (.mul (.mul (.atom entry1360) .one) expr17756)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr17756) (.mul (.mul (.atom entry1361) .one) expr17756)) (.nat 2)), (.div (.add expr17884 expr17884) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr17883) (.mul (.mul expr7851 .one) expr17883)) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry928) (.mul (.arg (.name .E)) (.atom entry225))) (.mul (.arg (.name .T1)) (.atom entry249)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry961) (.mul (.arg (.name .E)) (.atom entry229))) (.mul (.arg (.name .T1)) (.atom entry253))))) (.nat 2)),
  (.div (.add expr17907 expr17907) (.nat 2)), (.div (.add expr17914 expr17914) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr17913) (.mul (.mul expr7851 .one) expr17913)) (.nat 2)), (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17913) (.mul (.mul (.pow expr7851 2) .one) expr17913)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) expr17913) (.mul (.mul (.atom entry416) .one) expr17913)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) expr17913) (.mul (.mul (.atom entry1358) .one) expr17913)) (.nat 2))]
def expr17948 : Term Entry := (.sub (.sub (.atom entry894) (.mul (.arg (.name .E)) (.atom entry220))) (.mul (.arg (.name .T1)) (.atom entry243)))
def expr17949 : Term Entry := (.mul (.mul .one .one) expr17948)
def expr17960 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry896) (.mul (.arg (.name .E)) (.atom entry221))) (.mul (.arg (.name .T1)) (.atom entry244))))
def expr17967 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry891) (.mul (.arg (.name .E)) (.atom entry219))) (.mul (.arg (.name .T1)) (.atom entry242))))
def expr17974 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1008) (.mul (.arg (.name .E)) (.atom entry237))) (.mul (.arg (.name .T1)) (.atom entry263))))
def expr17980 : Term Entry := (.sub (.sub (.atom entry887) (.mul (.arg (.name .E)) (.atom entry218))) (.mul (.arg (.name .T1)) (.atom entry241)))
def expr17981 : Term Entry := (.mul (.mul .one .one) expr17980)
def expr18015 : Term Entry := (.sub (.sub (.atom entry882) (.mul (.arg (.name .E)) (.atom entry216))) (.mul (.arg (.name .T1)) (.atom entry239)))
def expr18016 : Term Entry := (.mul (.mul .one .one) expr18015)
def expr18027 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry884) (.mul (.arg (.name .E)) (.atom entry217))) (.mul (.arg (.name .T1)) (.atom entry240))))
def expr18034 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry879) (.mul (.arg (.name .E)) (.atom entry215))) (.mul (.arg (.name .T1)) (.atom entry238))))
def expr18053 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.atom entry1005) (.mul (.arg (.name .E)) (.atom entry234))) (.mul (.arg (.name .T1)) (.atom entry260))))
def traceBlocks4488 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one (.atom entry1353)) expr17913) (.mul (.mul (.atom entry1353) .one) expr17913)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1360)) expr17913) (.mul (.mul (.atom entry1360) .one) expr17913)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1361)) expr17913) (.mul (.mul (.atom entry1361) .one) expr17913)) (.nat 2)), (.div (.add expr17949 expr17949) (.nat 2)),
  (.div (.add (.mul (.mul .one expr7851) expr17948) (.mul (.mul expr7851 .one) expr17948)) (.nat 2)), (.div (.add expr17960 expr17960) (.nat 2)),
  (.div (.add expr17967 expr17967) (.nat 2)), (.div (.add expr17974 expr17974) (.nat 2)),
  (.div (.add expr17981 expr17981) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr17980) (.mul (.mul expr7851 .one) expr17980)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.pow expr7851 2)) expr17980) (.mul (.mul (.pow expr7851 2) .one) expr17980)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) expr17980) (.mul (.mul (.atom entry416) .one) expr17980)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) expr17980) (.mul (.mul (.atom entry1358) .one) expr17980)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1353)) expr17980) (.mul (.mul (.atom entry1353) .one) expr17980)) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1360)) expr17980) (.mul (.mul (.atom entry1360) .one) expr17980)) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1361)) expr17980) (.mul (.mul (.atom entry1361) .one) expr17980)) (.nat 2)),
  (.div (.add expr18016 expr18016) (.nat 2)), (.div (.add (.mul (.mul .one expr7851) expr18015) (.mul (.mul expr7851 .one) expr18015)) (.nat 2)),
  (.div (.add expr18027 expr18027) (.nat 2)), (.div (.add expr18034 expr18034) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.sub (.sub (.atom entry1006) (.mul (.arg (.name .E)) (.atom entry235))) (.mul (.arg (.name .T1)) (.atom entry261)))) (.mul (.mul .one .one) (.sub (.sub (.atom entry1007) (.mul (.arg (.name .E)) (.atom entry236))) (.mul (.arg (.name .T1)) (.atom entry262))))) (.nat 2)), (.div (.add expr18053 expr18053) (.nat 2)),
  expr7456, expr7462]
def expr18057 : Term Entry := (.div (.add (.mul expr7851 .one) (.mul .one expr7851)) (.nat 2))
def expr18059 : Term Entry := (.div (.add expr9326 expr9324) (.nat 2))
def expr18061 : Term Entry := (.div (.add (.mul expr7851 expr7851) (.mul expr7851 expr7851)) (.nat 2))
def expr18063 : Term Entry := (.div (.add (.mul (.atom entry1353) .one) (.mul .one (.atom entry1353))) (.nat 2))
def expr18065 : Term Entry := (.div (.add expr9367 expr9369) (.nat 2))
def expr18067 : Term Entry := (.div (.add expr9349 expr9351) (.nat 2))
def expr18069 : Term Entry := (.div (.add expr9373 expr9373) (.nat 2))
def expr18071 : Term Entry := (.div (.add (.mul (.pow expr7851 2) .one) (.mul .one (.pow expr7851 2))) (.nat 2))
def expr18073 : Term Entry := (.div (.add expr9332 expr9330) (.nat 2))
def expr18075 : Term Entry := (.div (.add expr9291 expr9293) (.nat 2))
def expr18077 : Term Entry := (.div (.add expr9357 expr9355) (.nat 2))
def expr18079 : Term Entry := (.div (.add expr9297 expr9297) (.nat 2))
def expr18093 : Term Entry := (.mul (.atom entry1353) expr9326)
def traceBlocks4512 : List (Term Entry) := [
  expr7466, expr18057,
  expr18059, expr18061,
  expr18063, expr18065,
  expr18067, expr18069,
  expr18071, expr18073,
  expr18075, expr18077,
  expr18079, (.div (.add (.mul expr9326 .one) (.mul .one expr9326)) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry1358)) (.mul (.atom entry1358) expr9326)) (.nat 2)), (.div (.add (.mul expr9326 expr7851) (.mul expr7851 expr9326)) (.nat 2)),
  (.div (.add (.mul expr9326 (.atom entry1353)) expr18093) (.nat 2)), (.div (.add (.mul expr9326 (.pow expr7851 2)) (.mul (.pow expr7851 2) expr9326)) (.nat 2)),
  (.div (.add (.mul expr9326 expr9326) (.mul expr9326 expr9326)) (.nat 2)), expr7458,
  (.div (.add expr1943 expr1941) (.nat 2)), (.div (.add (.mul (.atom entry416) expr7851) (.mul expr7851 (.atom entry416))) (.nat 2)),
  (.div (.add expr9363 expr9361) (.nat 2)), (.div (.add expr9311 expr9313) (.nat 2))]

#print axioms traceBlocks4512
end Erdos1020.Slice.Traces.Moments.Code
