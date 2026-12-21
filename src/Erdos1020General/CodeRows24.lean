import Erdos1020General.CodeRows23

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr20318 : Term Entry := (.mul expr7782 (.mul expr7851 expr7851))
def traceBlocks5208 : List (Term Entry) := [
  (.div (.add (.mul expr7737 expr9459) (.mul expr7737 expr9459)) (.nat 2)), expr7744,
  (.div (.add (.mul expr7737 (.mul (.atom entry416) expr7851)) (.mul expr7737 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7737 expr1943) (.mul expr7737 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7737 expr18506) (.mul expr7737 expr18505)) (.nat 2)), (.div (.add (.mul expr7737 expr9397) (.mul expr7737 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7737 expr9437) (.mul expr7737 expr9435)) (.nat 2)), expr7747,
  expr7785, (.div (.add (.mul expr7782 (.mul expr7851 .one)) (.mul expr7782 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr20318 expr20318) (.nat 2)), expr7796,
  (.div (.add (.mul expr7782 expr9324) (.mul expr7782 expr9326)) (.nat 2)), expr7803,
  (.div (.add (.mul expr7782 (.mul (.atom entry1359) .one)) (.mul expr7782 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7782 expr18513) (.mul expr7782 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7782 expr18509) (.mul expr7782 expr18510)) (.nat 2)), (.div (.add (.mul expr7782 expr18529) (.mul expr7782 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7782 (.mul (.atom entry1360) .one)) (.mul expr7782 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7782 expr9383) (.mul expr7782 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7782 expr9401) (.mul expr7782 expr9403)) (.nat 2)), (.div (.add (.mul expr7782 expr18536) (.mul expr7782 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7782 expr9413) (.mul expr7782 expr9413)) (.nat 2)), (.div (.add (.mul expr7782 (.mul (.atom entry1361) .one)) (.mul expr7782 (.mul .one (.atom entry1361)))) (.nat 2))]
def expr20404 : Term Entry := (.mul expr7805 (.mul expr7851 expr7851))
def traceBlocks5232 : List (Term Entry) := [
  (.div (.add (.mul expr7782 expr9423) (.mul expr7782 expr9425)) (.nat 2)), (.div (.add (.mul expr7782 expr9441) (.mul expr7782 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7782 expr18544) (.mul expr7782 expr18545)) (.nat 2)), (.div (.add (.mul expr7782 expr9453) (.mul expr7782 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7782 expr9459) (.mul expr7782 expr9459)) (.nat 2)), expr7789,
  (.div (.add (.mul expr7782 (.mul (.atom entry416) expr7851)) (.mul expr7782 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7782 expr1943) (.mul expr7782 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7782 expr18506) (.mul expr7782 expr18505)) (.nat 2)), (.div (.add (.mul expr7782 expr9397) (.mul expr7782 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7782 expr9437) (.mul expr7782 expr9435)) (.nat 2)), expr7792,
  expr7808, (.div (.add (.mul expr7805 (.mul expr7851 .one)) (.mul expr7805 (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr20404 expr20404) (.nat 2)), expr7819,
  (.div (.add (.mul expr7805 expr9324) (.mul expr7805 expr9326)) (.nat 2)), expr7826,
  (.div (.add (.mul expr7805 (.mul (.atom entry1359) .one)) (.mul expr7805 (.mul .one (.atom entry1359)))) (.nat 2)), (.div (.add (.mul expr7805 expr18513) (.mul expr7805 expr18514)) (.nat 2)),
  (.div (.add (.mul expr7805 expr18509) (.mul expr7805 expr18510)) (.nat 2)), (.div (.add (.mul expr7805 expr18529) (.mul expr7805 expr18529)) (.nat 2)),
  (.div (.add (.mul expr7805 (.mul (.atom entry1360) .one)) (.mul expr7805 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7805 expr9383) (.mul expr7805 expr9385)) (.nat 2))]
def expr20487 : Term Entry := (.mul (.mul expr7714 expr7737) (.mul .one .one))
def expr20494 : Term Entry := (.mul (.mul expr7714 expr7737) expr1899)
def expr20505 : Term Entry := (.mul (.mul expr7714 expr7737) expr1947)
def traceBlocks5256 : List (Term Entry) := [
  (.div (.add (.mul expr7805 expr9401) (.mul expr7805 expr9403)) (.nat 2)), (.div (.add (.mul expr7805 expr18536) (.mul expr7805 expr18537)) (.nat 2)),
  (.div (.add (.mul expr7805 expr9413) (.mul expr7805 expr9413)) (.nat 2)), (.div (.add (.mul expr7805 (.mul (.atom entry1361) .one)) (.mul expr7805 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7805 expr9423) (.mul expr7805 expr9425)) (.nat 2)), (.div (.add (.mul expr7805 expr9441) (.mul expr7805 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7805 expr18544) (.mul expr7805 expr18545)) (.nat 2)), (.div (.add (.mul expr7805 expr9453) (.mul expr7805 expr9455)) (.nat 2)),
  (.div (.add (.mul expr7805 expr9459) (.mul expr7805 expr9459)) (.nat 2)), expr7812,
  (.div (.add (.mul expr7805 (.mul (.atom entry416) expr7851)) (.mul expr7805 (.mul expr7851 (.atom entry416)))) (.nat 2)), (.div (.add (.mul expr7805 expr1943) (.mul expr7805 expr1941)) (.nat 2)),
  (.div (.add (.mul expr7805 expr18506) (.mul expr7805 expr18505)) (.nat 2)), (.div (.add (.mul expr7805 expr9397) (.mul expr7805 expr9395)) (.nat 2)),
  (.div (.add (.mul expr7805 expr9437) (.mul expr7805 expr9435)) (.nat 2)), expr7815,
  (.div (.add expr20487 expr20487) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) (.mul (.atom entry416) .one)) (.mul (.mul expr7714 expr7737) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add expr20494 expr20494) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) (.mul (.atom entry1358) .one)) (.mul (.mul expr7714 expr7737) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) expr1941) (.mul (.mul expr7714 expr7737) expr1943)) (.nat 2)), (.div (.add expr20505 expr20505) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) (.mul expr7851 .one)) (.mul (.mul expr7714 expr7737) (.mul .one expr7851))) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7714 expr7737) (.mul (.atom entry416) expr7851))) (.nat 2))]
def expr20520 : Term Entry := (.mul (.mul expr7714 expr7737) (.mul expr7851 expr7851))
def expr20539 : Term Entry := (.mul (.mul expr7714 expr7737) expr9413)
def expr20562 : Term Entry := (.mul (.mul expr7714 expr7737) expr9459)
def expr20566 : Term Entry := (.mul (.mul expr7782 expr7805) (.mul .one .one))
def expr20573 : Term Entry := (.mul (.mul expr7782 expr7805) expr1899)
def expr20584 : Term Entry := (.mul (.mul expr7782 expr7805) expr1947)
def expr20599 : Term Entry := (.mul (.mul expr7782 expr7805) (.mul expr7851 expr7851))
def traceBlocks5280 : List (Term Entry) := [
  (.div (.add (.mul (.mul expr7714 expr7737) expr9326) (.mul (.mul expr7714 expr7737) expr9324)) (.nat 2)), (.div (.add expr20520 expr20520) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) (.mul (.atom entry1360) .one)) (.mul (.mul expr7714 expr7737) (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) expr9395) (.mul (.mul expr7714 expr7737) expr9397)) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) expr9401) (.mul (.mul expr7714 expr7737) expr9403)) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) expr9383) (.mul (.mul expr7714 expr7737) expr9385)) (.nat 2)),
  (.div (.add expr20539 expr20539) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) (.mul (.atom entry1361) .one)) (.mul (.mul expr7714 expr7737) (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) expr9435) (.mul (.mul expr7714 expr7737) expr9437)) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) expr9441) (.mul (.mul expr7714 expr7737) expr9443)) (.nat 2)),
  (.div (.add (.mul (.mul expr7714 expr7737) expr9423) (.mul (.mul expr7714 expr7737) expr9425)) (.nat 2)), (.div (.add (.mul (.mul expr7714 expr7737) expr9453) (.mul (.mul expr7714 expr7737) expr9455)) (.nat 2)),
  (.div (.add expr20562 expr20562) (.nat 2)), (.div (.add expr20566 expr20566) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) (.mul (.atom entry416) .one)) (.mul (.mul expr7782 expr7805) (.mul .one (.atom entry416)))) (.nat 2)), (.div (.add expr20573 expr20573) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) (.mul (.atom entry1358) .one)) (.mul (.mul expr7782 expr7805) (.mul .one (.atom entry1358)))) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr1941) (.mul (.mul expr7782 expr7805) expr1943)) (.nat 2)),
  (.div (.add expr20584 expr20584) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) (.mul expr7851 .one)) (.mul (.mul expr7782 expr7805) (.mul .one expr7851))) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) (.mul expr7851 (.atom entry416))) (.mul (.mul expr7782 expr7805) (.mul (.atom entry416) expr7851))) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr9326) (.mul (.mul expr7782 expr7805) expr9324)) (.nat 2)),
  (.div (.add expr20599 expr20599) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) (.mul (.atom entry1360) .one)) (.mul (.mul expr7782 expr7805) (.mul .one (.atom entry1360)))) (.nat 2))]
def expr20618 : Term Entry := (.mul (.mul expr7782 expr7805) expr9413)
def expr20641 : Term Entry := (.mul (.mul expr7782 expr7805) expr9459)
def expr20644 : Term Entry := (.mul (.sub .one (.atom entry1360)) (.mul .one .one))
def expr20651 : Term Entry := (.mul (.sub .one (.atom entry1360)) expr1899)
def expr20662 : Term Entry := (.mul (.sub .one (.atom entry1360)) expr1947)
def expr20677 : Term Entry := (.mul (.sub .one (.atom entry1360)) (.mul expr7851 expr7851))
def traceBlocks5304 : List (Term Entry) := [
  (.div (.add (.mul (.mul expr7782 expr7805) expr9395) (.mul (.mul expr7782 expr7805) expr9397)) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr9401) (.mul (.mul expr7782 expr7805) expr9403)) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) expr9383) (.mul (.mul expr7782 expr7805) expr9385)) (.nat 2)), (.div (.add expr20618 expr20618) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) (.mul (.atom entry1361) .one)) (.mul (.mul expr7782 expr7805) (.mul .one (.atom entry1361)))) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr9435) (.mul (.mul expr7782 expr7805) expr9437)) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) expr9441) (.mul (.mul expr7782 expr7805) expr9443)) (.nat 2)), (.div (.add (.mul (.mul expr7782 expr7805) expr9423) (.mul (.mul expr7782 expr7805) expr9425)) (.nat 2)),
  (.div (.add (.mul (.mul expr7782 expr7805) expr9453) (.mul (.mul expr7782 expr7805) expr9455)) (.nat 2)), (.div (.add expr20641 expr20641) (.nat 2)),
  (.div (.add expr20644 expr20644) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry416) .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add expr20651 expr20651) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry1358) .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr1941) (.mul (.sub .one (.atom entry1360)) expr1943)) (.nat 2)), (.div (.add expr20662 expr20662) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul expr7851 .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one expr7851))) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul expr7851 (.atom entry416))) (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry416) expr7851))) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr9326) (.mul (.sub .one (.atom entry1360)) expr9324)) (.nat 2)), (.div (.add expr20677 expr20677) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry1360) .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) expr9395) (.mul (.sub .one (.atom entry1360)) expr9397)) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr9401) (.mul (.sub .one (.atom entry1360)) expr9403)) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) expr9383) (.mul (.sub .one (.atom entry1360)) expr9385)) (.nat 2))]
def expr20696 : Term Entry := (.mul (.sub .one (.atom entry1360)) expr9413)
def expr20719 : Term Entry := (.mul (.sub .one (.atom entry1360)) expr9459)
def expr20722 : Term Entry := (.mul (.atom entry1353) (.mul .one .one))
def expr20729 : Term Entry := (.mul (.atom entry1353) expr1899)
def expr20739 : Term Entry := (.mul (.atom entry1353) expr1947)
def expr20752 : Term Entry := (.mul (.atom entry1353) (.mul expr7851 expr7851))
def expr20771 : Term Entry := (.mul (.atom entry1353) expr9413)
def traceBlocks5328 : List (Term Entry) := [
  (.div (.add expr20696 expr20696) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) (.mul (.atom entry1361) .one)) (.mul (.sub .one (.atom entry1360)) (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr9435) (.mul (.sub .one (.atom entry1360)) expr9437)) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) expr9441) (.mul (.sub .one (.atom entry1360)) expr9443)) (.nat 2)),
  (.div (.add (.mul (.sub .one (.atom entry1360)) expr9423) (.mul (.sub .one (.atom entry1360)) expr9425)) (.nat 2)), (.div (.add (.mul (.sub .one (.atom entry1360)) expr9453) (.mul (.sub .one (.atom entry1360)) expr9455)) (.nat 2)),
  (.div (.add expr20719 expr20719) (.nat 2)), (.div (.add expr20722 expr20722) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) (.mul (.atom entry416) .one)) (.mul (.atom entry1353) (.mul .one (.atom entry416)))) (.nat 2)), (.div (.add expr20729 expr20729) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) (.mul (.atom entry1358) .one)) (.mul (.atom entry1353) (.mul .one (.atom entry1358)))) (.nat 2)), (.div (.add (.mul (.atom entry1353) expr1941) expr18151) (.nat 2)),
  (.div (.add expr20739 expr20739) (.nat 2)), (.div (.add (.mul (.atom entry1353) (.mul expr7851 .one)) (.mul (.atom entry1353) (.mul .one expr7851))) (.nat 2)),
  (.div (.add expr18128 (.mul (.atom entry1353) (.mul (.atom entry416) expr7851))) (.nat 2)), (.div (.add expr18093 (.mul (.atom entry1353) expr9324)) (.nat 2)),
  (.div (.add expr20752 expr20752) (.nat 2)), (.div (.add (.mul (.atom entry1353) (.mul (.atom entry1360) .one)) (.mul (.atom entry1353) (.mul .one (.atom entry1360)))) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) expr9395) (.mul (.atom entry1353) expr9397)) (.nat 2)), (.div (.add (.mul (.atom entry1353) expr9401) (.mul (.atom entry1353) expr9403)) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) expr9383) (.mul (.atom entry1353) expr9385)) (.nat 2)), (.div (.add expr20771 expr20771) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) (.mul (.atom entry1361) .one)) (.mul (.atom entry1353) (.mul .one (.atom entry1361)))) (.nat 2)), (.div (.add (.mul (.atom entry1353) expr9435) (.mul (.atom entry1353) expr9437)) (.nat 2))]
def expr20794 : Term Entry := (.mul (.atom entry1353) expr9459)
def expr20830 : Term Entry := (.mul expr7887 (.mul expr7851 expr7851))
def traceBlocks5352 : List (Term Entry) := [
  (.div (.add (.mul (.atom entry1353) expr9441) (.mul (.atom entry1353) expr9443)) (.nat 2)), (.div (.add (.mul (.atom entry1353) expr9423) (.mul (.atom entry1353) expr9425)) (.nat 2)),
  (.div (.add (.mul (.atom entry1353) expr9453) (.mul (.atom entry1353) expr9455)) (.nat 2)), (.div (.add expr20794 expr20794) (.nat 2)),
  (.div (.add (.mul expr7887 (.mul .one .one)) (.mul expr7887 (.mul .one .one))) (.nat 2)), (.div (.add (.mul expr7887 (.mul (.atom entry416) .one)) (.mul expr7887 (.mul .one (.atom entry416)))) (.nat 2)),
  (.div (.add (.mul expr7887 expr1899) (.mul expr7887 expr1899)) (.nat 2)), (.div (.add (.mul expr7887 (.mul (.atom entry1358) .one)) (.mul expr7887 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr7887 expr1941) (.mul expr7887 expr1943)) (.nat 2)), (.div (.add (.mul expr7887 expr1947) (.mul expr7887 expr1947)) (.nat 2)),
  (.div (.add (.mul expr7887 (.mul expr7851 .one)) (.mul expr7887 (.mul .one expr7851))) (.nat 2)), (.div (.add (.mul expr7887 (.mul expr7851 (.atom entry416))) (.mul expr7887 (.mul (.atom entry416) expr7851))) (.nat 2)),
  (.div (.add (.mul expr7887 expr9326) (.mul expr7887 expr9324)) (.nat 2)), (.div (.add expr20830 expr20830) (.nat 2)),
  (.div (.add (.mul expr7887 (.mul (.atom entry1360) .one)) (.mul expr7887 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr7887 expr9395) (.mul expr7887 expr9397)) (.nat 2)),
  (.div (.add (.mul expr7887 expr9401) (.mul expr7887 expr9403)) (.nat 2)), (.div (.add (.mul expr7887 expr9383) (.mul expr7887 expr9385)) (.nat 2)),
  (.div (.add (.mul expr7887 expr9413) (.mul expr7887 expr9413)) (.nat 2)), (.div (.add (.mul expr7887 (.mul (.atom entry1361) .one)) (.mul expr7887 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr7887 expr9435) (.mul expr7887 expr9437)) (.nat 2)), (.div (.add (.mul expr7887 expr9441) (.mul expr7887 expr9443)) (.nat 2)),
  (.div (.add (.mul expr7887 expr9423) (.mul expr7887 expr9425)) (.nat 2)), (.div (.add (.mul expr7887 expr9453) (.mul expr7887 expr9455)) (.nat 2))]
def expr20875 : Term Entry := (.mul (.add expr7945 expr7955) (.mul .one .one))
def expr20882 : Term Entry := (.mul (.add expr7945 expr7955) expr1899)
def expr20893 : Term Entry := (.mul (.add expr7945 expr7955) expr1947)
def expr20908 : Term Entry := (.mul (.add expr7945 expr7955) (.mul expr7851 expr7851))
def expr20927 : Term Entry := (.mul (.add expr7945 expr7955) expr9413)
def expr20950 : Term Entry := (.mul (.add expr7945 expr7955) expr9459)
def expr20953 : Term Entry := (.sub .one (.add expr7945 expr7955))
def expr20954 : Term Entry := (.mul expr20953 (.mul .one .one))
def traceBlocks5376 : List (Term Entry) := [
  (.div (.add (.mul expr7887 expr9459) (.mul expr7887 expr9459)) (.nat 2)), (.div (.add expr20875 expr20875) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) (.mul (.atom entry416) .one)) (.mul (.add expr7945 expr7955) (.mul .one (.atom entry416)))) (.nat 2)), (.div (.add expr20882 expr20882) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) (.mul (.atom entry1358) .one)) (.mul (.add expr7945 expr7955) (.mul .one (.atom entry1358)))) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr1941) (.mul (.add expr7945 expr7955) expr1943)) (.nat 2)),
  (.div (.add expr20893 expr20893) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) (.mul expr7851 .one)) (.mul (.add expr7945 expr7955) (.mul .one expr7851))) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) (.mul expr7851 (.atom entry416))) (.mul (.add expr7945 expr7955) (.mul (.atom entry416) expr7851))) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr9326) (.mul (.add expr7945 expr7955) expr9324)) (.nat 2)),
  (.div (.add expr20908 expr20908) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) (.mul (.atom entry1360) .one)) (.mul (.add expr7945 expr7955) (.mul .one (.atom entry1360)))) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) expr9395) (.mul (.add expr7945 expr7955) expr9397)) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr9401) (.mul (.add expr7945 expr7955) expr9403)) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) expr9383) (.mul (.add expr7945 expr7955) expr9385)) (.nat 2)), (.div (.add expr20927 expr20927) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) (.mul (.atom entry1361) .one)) (.mul (.add expr7945 expr7955) (.mul .one (.atom entry1361)))) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr9435) (.mul (.add expr7945 expr7955) expr9437)) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) expr9441) (.mul (.add expr7945 expr7955) expr9443)) (.nat 2)), (.div (.add (.mul (.add expr7945 expr7955) expr9423) (.mul (.add expr7945 expr7955) expr9425)) (.nat 2)),
  (.div (.add (.mul (.add expr7945 expr7955) expr9453) (.mul (.add expr7945 expr7955) expr9455)) (.nat 2)), (.div (.add expr20950 expr20950) (.nat 2)),
  (.div (.add expr20954 expr20954) (.nat 2)), (.div (.add (.mul expr20953 (.mul (.atom entry416) .one)) (.mul expr20953 (.mul .one (.atom entry416)))) (.nat 2))]
def expr20987 : Term Entry := (.mul expr20953 (.mul expr7851 expr7851))
def traceBlocks5400 : List (Term Entry) := [
  (.div (.add (.mul expr20953 expr1899) (.mul expr20953 expr1899)) (.nat 2)), (.div (.add (.mul expr20953 (.mul (.atom entry1358) .one)) (.mul expr20953 (.mul .one (.atom entry1358)))) (.nat 2)),
  (.div (.add (.mul expr20953 expr1941) (.mul expr20953 expr1943)) (.nat 2)), (.div (.add (.mul expr20953 expr1947) (.mul expr20953 expr1947)) (.nat 2)),
  (.div (.add (.mul expr20953 (.mul expr7851 .one)) (.mul expr20953 (.mul .one expr7851))) (.nat 2)), (.div (.add (.mul expr20953 (.mul expr7851 (.atom entry416))) (.mul expr20953 (.mul (.atom entry416) expr7851))) (.nat 2)),
  (.div (.add (.mul expr20953 expr9326) (.mul expr20953 expr9324)) (.nat 2)), (.div (.add expr20987 expr20987) (.nat 2)),
  (.div (.add (.mul expr20953 (.mul (.atom entry1360) .one)) (.mul expr20953 (.mul .one (.atom entry1360)))) (.nat 2)), (.div (.add (.mul expr20953 expr9395) (.mul expr20953 expr9397)) (.nat 2)),
  (.div (.add (.mul expr20953 expr9401) (.mul expr20953 expr9403)) (.nat 2)), (.div (.add (.mul expr20953 expr9383) (.mul expr20953 expr9385)) (.nat 2)),
  (.div (.add (.mul expr20953 expr9413) (.mul expr20953 expr9413)) (.nat 2)), (.div (.add (.mul expr20953 (.mul (.atom entry1361) .one)) (.mul expr20953 (.mul .one (.atom entry1361)))) (.nat 2)),
  (.div (.add (.mul expr20953 expr9435) (.mul expr20953 expr9437)) (.nat 2)), (.div (.add (.mul expr20953 expr9441) (.mul expr20953 expr9443)) (.nat 2)),
  (.div (.add (.mul expr20953 expr9423) (.mul expr20953 expr9425)) (.nat 2)), (.div (.add (.mul expr20953 expr9453) (.mul expr20953 expr9455)) (.nat 2)),
  (.div (.add (.mul expr20953 expr9459) (.mul expr20953 expr9459)) (.nat 2))]
def traceBlocks : List (Term Entry) :=
  traceBlocks2280 ++ traceBlocks2304 ++ traceBlocks2328 ++ traceBlocks2352 ++ traceBlocks2376 ++
  traceBlocks2400 ++ traceBlocks2424 ++ traceBlocks2448 ++ traceBlocks2472 ++ traceBlocks2496 ++
  traceBlocks2520 ++ traceBlocks2544 ++ traceBlocks2568 ++ traceBlocks2592 ++ traceBlocks2616 ++
  traceBlocks2640 ++ traceBlocks2664 ++ traceBlocks2688 ++ traceBlocks2712 ++ traceBlocks2736 ++
  traceBlocks2760 ++ traceBlocks2784 ++ traceBlocks2808 ++ traceBlocks2832 ++ traceBlocks2856 ++
  traceBlocks2880 ++ traceBlocks2904 ++ traceBlocks2928 ++ traceBlocks2952 ++ traceBlocks2976 ++
  traceBlocks3000 ++ traceBlocks3024 ++ traceBlocks3048 ++ traceBlocks3072 ++ traceBlocks3096 ++
  traceBlocks3120 ++ traceBlocks3144 ++ traceBlocks3168 ++ traceBlocks3192 ++ traceBlocks3216 ++
  traceBlocks3240 ++ traceBlocks3264 ++ traceBlocks3288 ++ traceBlocks3312 ++ traceBlocks3336 ++
  traceBlocks3360 ++ traceBlocks3384 ++ traceBlocks3408 ++ traceBlocks3432 ++ traceBlocks3456 ++
  traceBlocks3480 ++ traceBlocks3504 ++ traceBlocks3528 ++ traceBlocks3552 ++ traceBlocks3576 ++
  traceBlocks3600 ++ traceBlocks3624 ++ traceBlocks3648 ++ traceBlocks3672 ++ traceBlocks3696 ++
  traceBlocks3720 ++ traceBlocks3744 ++ traceBlocks3768 ++ traceBlocks3792 ++ traceBlocks3816 ++
  traceBlocks3840 ++ traceBlocks3864 ++ traceBlocks3888 ++ traceBlocks3912 ++ traceBlocks3936 ++
  traceBlocks3960 ++ traceBlocks3984 ++ traceBlocks4008 ++ traceBlocks4032 ++ traceBlocks4056 ++
  traceBlocks4080 ++ traceBlocks4104 ++ traceBlocks4128 ++ traceBlocks4152 ++ traceBlocks4176 ++
  traceBlocks4200 ++ traceBlocks4224 ++ traceBlocks4248 ++ traceBlocks4272 ++ traceBlocks4296 ++
  traceBlocks4320 ++ traceBlocks4344 ++ traceBlocks4368 ++ traceBlocks4392 ++ traceBlocks4416 ++
  traceBlocks4440 ++ traceBlocks4464 ++ traceBlocks4488 ++ traceBlocks4512 ++ traceBlocks4536 ++
  traceBlocks4560 ++ traceBlocks4584 ++ traceBlocks4608 ++ traceBlocks4632 ++ traceBlocks4656 ++
  traceBlocks4680 ++ traceBlocks4704 ++ traceBlocks4728 ++ traceBlocks4752 ++ traceBlocks4776 ++
  traceBlocks4800 ++ traceBlocks4824 ++ traceBlocks4848 ++ traceBlocks4872 ++ traceBlocks4896 ++
  traceBlocks4920 ++ traceBlocks4944 ++ traceBlocks4968 ++ traceBlocks4992 ++ traceBlocks5016 ++
  traceBlocks5040 ++ traceBlocks5064 ++ traceBlocks5088 ++ traceBlocks5112 ++ traceBlocks5136 ++
  traceBlocks5160 ++ traceBlocks5184 ++ traceBlocks5208 ++ traceBlocks5232 ++ traceBlocks5256 ++
  traceBlocks5280 ++ traceBlocks5304 ++ traceBlocks5328 ++ traceBlocks5352 ++ traceBlocks5376 ++
  traceBlocks5400

#print axioms traceBlocks
end Erdos1020.Slice.Traces.Moments.Code
