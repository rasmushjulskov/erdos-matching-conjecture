import Erdos1020General.CodeRows11

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def traceRows2278 : List (Term Entry) := [
  (.mul expr7871 expr7887), (.mul expr7851 expr7887)]
def traceRows : List (Term Entry) :=
  traceRows2062 ++ traceRows2086 ++ traceRows2110 ++ traceRows2134 ++ traceRows2158 ++
  traceRows2182 ++ traceRows2206 ++ traceRows2230 ++ traceRows2254 ++ traceRows2278
def expr8535 : Term Entry := (.div (.add (.atom entry1353) (.atom entry1353)) (.nat 2))
def expr8537 : Term Entry := (.div (.add (.atom entry1354) (.atom entry1354)) (.nat 2))
def expr8539 : Term Entry := (.div (.add (.atom entry1355) (.atom entry1355)) (.nat 2))
def expr8546 : Term Entry := (.add (.arg (.name .Cu)) expr7869)
def expr8549 : Term Entry := (.mul (.arg (.name .Cu)) expr7869)
def expr8551 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1352)) (.atom entry1353)) (.mul expr8549 (.atom entry1351)))
def expr8557 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1353)) (.atom entry1354)) (.mul expr8549 (.atom entry1352)))
def expr8563 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1354)) (.atom entry1355)) (.mul expr8549 (.atom entry1353)))
def expr8565 : Term Entry := (.div (.add expr8563 expr8563) (.nat 2))
def expr8569 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1355)) (.atom entry1356)) (.mul expr8549 (.atom entry1354)))
def expr8575 : Term Entry := (.sub (.sub (.mul expr8546 (.atom entry1356)) (.atom entry1357)) (.mul expr8549 (.atom entry1355)))
def expr8579 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1351)) (.atom entry1352))
def expr8583 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1352)) (.atom entry1353))
def expr8587 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1353)) (.atom entry1354))
def expr8589 : Term Entry := (.div (.add expr8587 expr8587) (.nat 2))
def expr8591 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1354)) (.atom entry1355))
def expr8595 : Term Entry := (.sub (.mul (.arg (.name .Cu)) (.atom entry1355)) (.atom entry1356))
def expr8599 : Term Entry := (.sub (.atom entry1352) (.mul expr7869 (.atom entry1351)))
def expr8603 : Term Entry := (.sub (.atom entry1353) (.mul expr7869 (.atom entry1352)))
def traceBlocks2280 : List (Term Entry) := [
  (.div (.add (.atom entry1351) (.atom entry1351)) (.nat 2)), (.div (.add (.atom entry1352) (.atom entry1352)) (.nat 2)),
  expr8535, expr8535,
  expr8537, expr8539,
  expr8537, expr8539,
  (.div (.add (.atom entry1356) (.atom entry1356)) (.nat 2)), (.div (.add (.atom entry1357) (.atom entry1357)) (.nat 2)),
  (.div (.add expr8551 expr8551) (.nat 2)), (.div (.add expr8557 expr8557) (.nat 2)),
  expr8565, expr8565,
  (.div (.add expr8569 expr8569) (.nat 2)), (.div (.add expr8575 expr8575) (.nat 2)),
  (.div (.add expr8579 expr8579) (.nat 2)), (.div (.add expr8583 expr8583) (.nat 2)),
  expr8589, expr8589,
  (.div (.add expr8591 expr8591) (.nat 2)), (.div (.add expr8595 expr8595) (.nat 2)),
  (.div (.add expr8599 expr8599) (.nat 2)), (.div (.add expr8603 expr8603) (.nat 2))]
def expr8607 : Term Entry := (.sub (.atom entry1354) (.mul expr7869 (.atom entry1353)))
def expr8609 : Term Entry := (.div (.add expr8607 expr8607) (.nat 2))
def expr8611 : Term Entry := (.sub (.atom entry1355) (.mul expr7869 (.atom entry1354)))
def expr8615 : Term Entry := (.sub (.atom entry1356) (.mul expr7869 (.atom entry1355)))
def expr8623 : Term Entry := (.div (.add expr8464 expr8464) (.nat 2))
def expr8624 : Term Entry := (.sub (.atom entry1343) (.atom entry1356))
def expr8627 : Term Entry := (.sub (.atom entry1344) (.atom entry1357))
def expr8630 : Term Entry := (.add (.arg (.name .Cu)) (.neg (.arg (.name .Ju))))
def expr8633 : Term Entry := (.mul (.arg (.name .Cu)) (.neg (.arg (.name .Ju))))
def expr8635 : Term Entry := (.sub (.sub (.mul expr8630 expr8440) expr8464) (.mul expr8633 expr7888))
def expr8641 : Term Entry := (.sub (.sub (.mul expr8630 expr8464) expr8624) (.mul expr8633 expr8440))
def expr8647 : Term Entry := (.sub (.sub (.mul expr8630 expr8624) expr8627) (.mul expr8633 expr8464))
def expr8651 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr7888) expr8440)
def expr8655 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr8440) expr8464)
def expr8659 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr8464) expr8624)
def expr8663 : Term Entry := (.sub expr8440 (.mul (.neg (.arg (.name .Ju))) expr7888))
def expr8667 : Term Entry := (.sub expr8464 (.mul (.neg (.arg (.name .Ju))) expr8440))
def expr8671 : Term Entry := (.sub expr8624 (.mul (.neg (.arg (.name .Ju))) expr8464))
def expr8674 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8224)
def expr8677 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8226)
def expr8680 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr7888)
def expr8682 : Term Entry := (.div (.add expr8680 expr8680) (.nat 2))
def expr8683 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8440)
def expr8685 : Term Entry := (.div (.add expr8683 expr8683) (.nat 2))
def traceBlocks2304 : List (Term Entry) := [
  expr8609, expr8609,
  (.div (.add expr8611 expr8611) (.nat 2)), (.div (.add expr8615 expr8615) (.nat 2)),
  (.div (.add expr7888 expr7888) (.nat 2)), (.div (.add expr8440 expr8440) (.nat 2)),
  expr8623, expr8623,
  (.div (.add expr8624 expr8624) (.nat 2)), (.div (.add expr8627 expr8627) (.nat 2)),
  (.div (.add expr8635 expr8635) (.nat 2)), (.div (.add expr8641 expr8641) (.nat 2)),
  (.div (.add expr8647 expr8647) (.nat 2)), (.div (.add expr8651 expr8651) (.nat 2)),
  (.div (.add expr8655 expr8655) (.nat 2)), (.div (.add expr8659 expr8659) (.nat 2)),
  (.div (.add expr8663 expr8663) (.nat 2)), (.div (.add expr8667 expr8667) (.nat 2)),
  (.div (.add expr8671 expr8671) (.nat 2)), (.div (.add expr8674 expr8674) (.nat 2)),
  (.div (.add expr8677 expr8677) (.nat 2)), expr8682,
  expr8682, expr8685]
def expr8686 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8464)
def expr8688 : Term Entry := (.div (.add expr8686 expr8686) (.nat 2))
def expr8689 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8624)
def expr8692 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8627)
def expr8699 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub (.sub (.mul expr8630 expr8226) expr7888) (.mul expr8633 expr8224)))
def expr8706 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub (.sub (.mul expr8630 expr7888) expr8440) (.mul expr8633 expr8226)))
def expr8709 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8635)
def expr8711 : Term Entry := (.div (.add expr8709 expr8709) (.nat 2))
def expr8712 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8641)
def expr8715 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr8647)
def expr8723 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1352)) (.atom entry1353)) (.mul (.mul expr7867 expr7869) (.atom entry1351)))
def expr8729 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1353)) (.atom entry1354)) (.mul (.mul expr7867 expr7869) (.atom entry1352)))
def expr8735 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1354)) (.atom entry1355)) (.mul (.mul expr7867 expr7869) (.atom entry1353)))
def expr8737 : Term Entry := (.div (.add expr8735 expr8735) (.nat 2))
def expr8741 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1355)) (.atom entry1356)) (.mul (.mul expr7867 expr7869) (.atom entry1354)))
def expr8747 : Term Entry := (.sub (.sub (.mul (.add expr7867 expr7869) (.atom entry1356)) (.atom entry1357)) (.mul (.mul expr7867 expr7869) (.atom entry1355)))
def expr8772 : Term Entry := (.add (.mul (.sub .one (.arg (.name .Bt))) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.pow (.arg (.name .dm)) 2))) (.atom entry1349)) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.pow (.arg (.name .dm)) 2)) .one) expr8125) (.atom entry1336))) (.sub (.arg (.name .m)) .one))) (.mul (.arg (.name .Bt)) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.pow (.arg (.name .fm)) 2))) (.atom entry1350)) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.pow (.arg (.name .fm)) 2)) .one) expr8125) (.atom entry1337))) (.sub (.arg (.name .m)) .one))))
def traceBlocks2328 : List (Term Entry) := [
  expr8688, expr8685,
  expr8688, (.div (.add expr8689 expr8689) (.nat 2)),
  (.div (.add expr8692 expr8692) (.nat 2)), (.div (.add expr8699 expr8699) (.nat 2)),
  (.div (.add expr8706 expr8706) (.nat 2)), expr8711,
  expr8711, (.div (.add expr8712 expr8712) (.nat 2)),
  (.div (.add expr8715 expr8715) (.nat 2)), (.div (.add expr8723 expr8723) (.nat 2)),
  (.div (.add expr8729 expr8729) (.nat 2)), expr8737,
  expr8737, (.div (.add expr8741 expr8741) (.nat 2)),
  (.div (.add expr8747 expr8747) (.nat 2)), expr7335,
  expr7337, expr7339,
  expr8535, expr8537,
  expr8535, (.div (.add expr8772 expr8772) (.nat 2))]
def expr8788 : Term Entry := (.mul (.pow (.mul (.div .one (.arg (.name .m))) (.arg (.name .amplitude))) 2) (.div (.sub .one (.arg (.name .baseRate))) (.arg (.name .baseRate))))
def expr8791 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div .one (.arg (.name .r))))
def expr8795 : Term Entry := (.mul .one (.div .one (.arg (.name .r))))
def expr8805 : Term Entry := (.sub (.atom entry40) (.atom entry62))
def expr8808 : Term Entry := (.sub (.atom entry252) (.atom entry274))
def expr8812 : Term Entry := (.sub (.sub (.mul expr7867 expr8226) expr7888) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr8226 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry73))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry99)))))) (.add (.mul (.mul expr7942 expr7960) expr8805) (.mul expr8091 expr8808))))
def expr8814 : Term Entry := (.mul (.div .one (.arg (.name .r))) .one)
def expr8828 : Term Entry := (.sub (.atom entry44) (.atom entry68))
def expr8832 : Term Entry := (.sub (.atom entry256) (.atom entry280))
def expr8836 : Term Entry := (.sub (.sub (.mul expr7867 expr7888) expr8440) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr7888 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry74))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry103)))))) (.add (.mul (.mul expr7942 expr7960) expr8828) (.mul expr8091 expr8832))))
def expr8859 : Term Entry := (.sub (.atom entry45) (.atom entry70))
def expr8863 : Term Entry := (.sub (.atom entry257) (.atom entry282))
def expr8868 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.mul expr7867 expr8440) expr8464) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr8440 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry75))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry104)))))) (.add (.mul (.mul expr7942 expr7960) expr8859) (.mul expr8091 expr8863)))))
def expr8886 : Term Entry := (.sub (.atom entry46) (.atom entry71))
def expr8890 : Term Entry := (.sub (.atom entry258) (.atom entry283))
def expr8895 : Term Entry := (.mul (.mul .one .one) (.sub (.sub (.mul expr7867 expr8464) expr8624) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr8464 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry76))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry105)))))) (.add (.mul (.mul expr7942 expr7960) expr8886) (.mul expr8091 expr8890)))))
def expr8903 : Term Entry := (.div (.sub (.mul (.div expr8226 expr13) (.atom entry1349)) expr8805) expr8174)
def expr8908 : Term Entry := (.div (.sub (.mul (.div expr8226 expr13) (.atom entry1350)) expr8808) expr8197)
def expr8913 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry73))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry99))))
def expr8915 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8903)) (.mul (.sub .one (.arg (.name .fk))) expr8908)) expr8913))
def expr8922 : Term Entry := (.div (.sub (.mul (.div expr7888 expr13) (.atom entry1349)) expr8828) expr8174)
def expr8927 : Term Entry := (.div (.sub (.mul (.div expr7888 expr13) (.atom entry1350)) expr8832) expr8197)
def expr8932 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry74))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry103))))
def expr8934 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8922)) (.mul (.sub .one (.arg (.name .fk))) expr8927)) expr8932))
def expr8944 : Term Entry := (.div (.sub (.mul (.div expr8440 expr13) (.atom entry1349)) expr8859) expr8174)
def expr8949 : Term Entry := (.div (.sub (.mul (.div expr8440 expr13) (.atom entry1350)) expr8863) expr8197)
def expr8954 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry75))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry104))))
def expr8957 : Term Entry := (.mul (.mul .one .one) (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8944)) (.mul (.sub .one (.arg (.name .fk))) expr8949)) expr8954)))
def expr8962 : Term Entry := (.div (.sub (.mul (.div expr8464 expr13) (.atom entry1349)) expr8886) expr8174)
def expr8967 : Term Entry := (.div (.sub (.mul (.div expr8464 expr13) (.atom entry1350)) expr8890) expr8197)
def expr8972 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry76))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry105))))
def expr8975 : Term Entry := (.mul (.mul .one .one) (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8962)) (.mul (.sub .one (.arg (.name .fk))) expr8967)) expr8972)))
def expr8994 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8903) (.mul expr8181 (.mul (.div expr8226 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8908) (.mul expr8203 (.mul (.div expr8226 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8913))
def expr9012 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8922) (.mul expr8181 (.mul (.div expr7888 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8927) (.mul expr8203 (.mul (.div expr7888 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8932))
def expr9034 : Term Entry := (.mul (.mul .one .one) (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8944) (.mul expr8181 (.mul (.div expr8440 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8949) (.mul expr8203 (.mul (.div expr8440 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8954)))
def expr9051 : Term Entry := (.mul (.mul .one .one) (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8962) (.mul expr8181 (.mul (.div expr8464 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8967) (.mul expr8203 (.mul (.div expr8464 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8972)))
def expr9059 : Term Entry := (.sub (.sub (.mul expr7867 (.atom entry1351)) (.atom entry1352)) (.add (.mul (.mul expr7942 expr7960) (.atom entry47)) (.mul expr8091 (.atom entry259))))
def traceBlocks2352 : List (Term Entry) := [
  (.div (.add (.atom entry1347) (.atom entry1347)) (.nat 2)), (.div (.add .one .one) (.nat 2)),
  (.div (.add expr8148 expr8148) (.nat 2)), (.div (.add .zero .zero) (.nat 2)),
  (.div (.add expr8788 expr8788) (.nat 2)), (.div (.add (.mul expr8791 expr8251) (.mul expr8791 expr8251)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8812) (.mul expr8814 expr8812)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr8836) (.mul (.mul .one .one) expr8836)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8836) (.mul expr8814 expr8836)) (.nat 2)), (.div (.add expr8868 expr8868) (.nat 2)),
  (.div (.add expr8895 expr8895) (.nat 2)), (.div (.add (.mul expr8791 expr8267) (.mul expr8791 expr8267)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8915) (.mul expr8814 expr8915)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr8934) (.mul (.mul .one .one) expr8934)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8934) (.mul expr8814 expr8934)) (.nat 2)), (.div (.add expr8957 expr8957) (.nat 2)),
  (.div (.add expr8975 expr8975) (.nat 2)), (.div (.add (.mul expr8791 expr8282) (.mul expr8791 expr8282)) (.nat 2)),
  (.div (.add (.mul expr8795 expr8994) (.mul expr8814 expr8994)) (.nat 2)), (.div (.add (.mul (.mul .one .one) expr9012) (.mul (.mul .one .one) expr9012)) (.nat 2)),
  (.div (.add (.mul expr8795 expr9012) (.mul expr8814 expr9012)) (.nat 2)), (.div (.add expr9034 expr9034) (.nat 2)),
  (.div (.add expr9051 expr9051) (.nat 2)), (.div (.add expr9059 expr9059) (.nat 2))]
def expr9067 : Term Entry := (.sub (.sub (.mul expr7867 (.atom entry1352)) (.atom entry1353)) (.add (.mul (.mul expr7942 expr7960) (.atom entry62)) (.mul expr8091 (.atom entry274))))
def expr9075 : Term Entry := (.sub (.sub (.mul expr7867 (.atom entry1353)) (.atom entry1354)) (.add (.mul (.mul expr7942 expr7960) (.atom entry68)) (.mul expr8091 (.atom entry280))))
def expr9079 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr9059) expr9067)
def expr9083 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr9067) expr9075)
def expr9092 : Term Entry := (.sub (.sub (.mul expr7867 (.atom entry1354)) (.atom entry1355)) (.add (.mul (.mul expr7942 expr7960) (.atom entry70)) (.mul expr8091 (.atom entry282))))
def expr9093 : Term Entry := (.sub (.mul (.arg (.name .Cu)) expr9075) expr9092)
def expr9097 : Term Entry := (.sub expr9067 (.mul (.atom entry1348) expr9059))
def expr9101 : Term Entry := (.sub expr9075 (.mul (.atom entry1348) expr9067))
def expr9105 : Term Entry := (.sub expr9092 (.mul (.atom entry1348) expr9075))
def expr9116 : Term Entry := (.mul (.mul expr13 (.arg (.name .m))) (.sub .one (.div (.div .one (.arg (.name .r))) expr7360)))
def expr9124 : Term Entry := (.div (.sub (.mul (.mul (.arg (.name .b)) (.mul expr13 (.arg (.name .m)))) expr7851) (.mul (.arg (.name .B)) (.atom entry0))) (.sub .one (.arg (.name .B))))
def expr9134 : Term Entry := (.mul (.arg (.name .D)) (.atom entry190))
def expr9141 : Term Entry := (.mul (.arg (.name .D)) (.sub (.nat 0) (.div .one expr7360)))
def expr9143 : Term Entry := (.div (.mul expr9141 expr9124) expr9116)
def expr9144 : Term Entry := (.sub (.div (.sub (.mul (.arg (.name .b)) (.mul (.arg (.name .D)) (.sub (.atom entry194) expr28))) (.mul (.arg (.name .B)) expr9134)) (.sub .one (.arg (.name .B)))) expr9143)
def expr9148 : Term Entry := (.sub (.mul (.arg (.name .D)) (.sub (.atom entry77) (.atom entry697))) expr9143)
def expr9150 : Term Entry := (.add expr9144 (.mul (.arg (.name .lo)) expr9148))
def expr9154 : Term Entry := (.div (.mul expr9141 (.atom entry0)) expr9116)
def expr9159 : Term Entry := (.sub (.mul (.arg (.name .D)) (.sub (.atom entry368) (.atom entry1286))) expr9154)
def expr9161 : Term Entry := (.add (.sub expr9134 expr9154) (.mul (.arg (.name .lo)) expr9159))
def expr9166 : Term Entry := (.div (.sub (.arg (.name .D)) (.arg (.name .Dm))) (.arg (.name .rho)))
def expr9171 : Term Entry := (.div (.mul expr9141 expr9141) expr9116)
def expr9172 : Term Entry := (.sub (.mul (.arg (.name .D)) (.add expr9166 (.mul expr220 (.arg (.name .Fm))))) expr9171)
def expr9175 : Term Entry := (.sub (.mul (.arg (.name .D)) (.sub .one (.arg (.name .D)))) expr9171)
def expr9177 : Term Entry := (.add expr9172 (.mul (.arg (.name .lo)) expr9175))
def expr9185 : Term Entry := (.mul (.arg (.name .E)) (.atom entry201))
def expr9191 : Term Entry := (.mul (.arg (.name .E)) (.sub (.nat 1) (.div .one expr7360)))
def expr9193 : Term Entry := (.div (.mul expr9191 expr9124) expr9116)
def expr9194 : Term Entry := (.sub (.div (.sub (.mul (.arg (.name .b)) (.mul (.arg (.name .E)) (.sub (.atom entry205) expr28))) (.mul (.arg (.name .B)) expr9185)) (.sub .one (.arg (.name .B)))) expr9193)
def expr9197 : Term Entry := (.sub (.mul (.arg (.name .E)) (.sub (.atom entry81) (.atom entry697))) expr9193)
def expr9199 : Term Entry := (.add expr9194 (.mul (.arg (.name .lo)) expr9197))
def traceBlocks2376 : List (Term Entry) := [
  (.div (.add expr9067 expr9067) (.nat 2)), (.div (.add expr9075 expr9075) (.nat 2)),
  (.div (.add expr9079 expr9079) (.nat 2)), (.div (.add expr9083 expr9083) (.nat 2)),
  (.div (.add expr9093 expr9093) (.nat 2)), (.div (.add expr9097 expr9097) (.nat 2)),
  (.div (.add expr9101 expr9101) (.nat 2)), (.div (.add expr9105 expr9105) (.nat 2)),
  (.div (.add expr7891 expr7891) (.nat 2)), (.div (.add expr8450 expr8450) (.nat 2)),
  (.div (.add expr8476 expr8476) (.nat 2)), (.div (.add expr9116 expr9116) (.nat 2)),
  (.div (.add expr9124 expr9124) (.nat 2)), expr294,
  (.div (.add (.atom entry0) (.atom entry0)) (.nat 2)), expr296,
  expr298, expr314,
  expr330, expr336,
  (.div (.add expr9150 expr9150) (.nat 2)), (.div (.add expr9161 expr9161) (.nat 2)),
  (.div (.add expr9177 expr9177) (.nat 2)), (.div (.add expr9199 expr9199) (.nat 2))]
def expr9203 : Term Entry := (.div (.mul expr9191 (.atom entry0)) expr9116)
def expr9208 : Term Entry := (.sub (.mul (.arg (.name .E)) (.sub (.atom entry391) (.atom entry1286))) expr9203)
def expr9210 : Term Entry := (.add (.sub expr9185 expr9203) (.mul (.arg (.name .lo)) expr9208))
def expr9213 : Term Entry := (.mul (.arg (.name .E)) expr9166)
def expr9215 : Term Entry := (.div (.mul expr9191 expr9141) expr9116)
def expr9219 : Term Entry := (.sub (.mul (.arg (.name .E)) (.sub .zero (.arg (.name .D)))) expr9215)
def expr9223 : Term Entry := (.div (.mul expr9141 expr9191) expr9116)
def expr9227 : Term Entry := (.sub (.mul (.arg (.name .D)) (.sub .zero (.arg (.name .E)))) expr9223)
def expr9234 : Term Entry := (.div (.mul expr9191 expr9191) expr9116)
def expr9235 : Term Entry := (.sub (.div expr9213 expr217) expr9234)
def expr9237 : Term Entry := (.sub (.mul (.arg (.name .E)) (.sub .one (.arg (.name .E)))) expr9234)
def expr9239 : Term Entry := (.add expr9235 (.mul (.arg (.name .lo)) expr9237))
def expr9243 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9148) expr9144)
def expr9247 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9159) (.sub expr9134 expr9154))
def expr9251 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9175) expr9172)
def expr9255 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9197) expr9194)
def expr9259 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9208) (.sub expr9185 expr9203))
def expr9269 : Term Entry := (.sub (.mul (.arg (.name .hi)) expr9237) expr9235)
def expr9272 : Term Entry := (.mul (.mul .one .one) (.atom entry368))
def expr9282 : Term Entry := (.mul (.mul expr7851 expr7851) (.atom entry368))
def expr9291 : Term Entry := (.mul (.pow expr7851 2) expr7851)
def expr9293 : Term Entry := (.mul expr7851 (.pow expr7851 2))
def expr9297 : Term Entry := (.mul (.pow expr7851 2) (.pow expr7851 2))
def expr9311 : Term Entry := (.mul (.atom entry416) (.pow expr7851 2))

#print axioms expr9311
end Erdos1020.Slice.Traces.Moments.Code
