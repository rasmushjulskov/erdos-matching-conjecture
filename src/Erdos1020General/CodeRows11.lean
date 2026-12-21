import Erdos1020General.CodeRows10

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr7851 : Term Entry := (.div (.atom entry1352) (.mul (.arg (.name .m)) expr13))
def expr7853 : Term Entry := (.sub expr7851 (.atom entry1348))
def expr7855 : Term Entry := (.sub (.atom entry1348) (.atom entry1359))
def expr7858 : Term Entry := (.div (.div .one (.arg (.name .r))) (.mul (.add .one (.div .one (.arg (.name .m)))) expr217))
def expr7861 : Term Entry := (.sub expr7851 (.mul (.neg expr7858) expr7851))
def expr7867 : Term Entry := (.sub expr7355 (.div (.mul (.mul (.mul (.mul (.arg (.name .fac)) (.arg (.name .B))) (.div .one (.arg (.name .r)))) (.sub .one expr212)) expr7360) (.arg (.name .b))))
def expr7869 : Term Entry := (.mul (.neg expr7858) (.arg (.name .Cu)))
def expr7871 : Term Entry := (.sub (.arg (.name .Cu)) expr7851)
def expr7873 : Term Entry := (.sub (.atom entry1348) (.mul (.neg expr7858) expr7851))
def expr7874 : Term Entry := (.sub expr7867 (.atom entry1348))
def expr7875 : Term Entry := (.sub (.atom entry1348) expr7869)
def expr7876 : Term Entry := (.sub (.arg (.name .Cu)) (.atom entry1348))
def expr7878 : Term Entry := (.sub (.atom entry1359) (.mul (.neg expr7858) expr7851))
def expr7880 : Term Entry := (.sub (.atom entry1359) expr7869)
def expr7881 : Term Entry := (.sub (.arg (.name .Cu)) (.atom entry1359))
def expr7887 : Term Entry := (.sub (.atom entry1353) (.mul (.mul expr13 (.arg (.name .m))) (.pow expr7851 2)))
def expr7888 : Term Entry := (.sub (.atom entry1340) (.atom entry1353))
def expr7891 : Term Entry := (.sub expr7888 (.mul (.mul (.mul expr13 (.arg (.name .m))) expr7858) (.pow expr7851 2)))
def expr7896 : Term Entry := (.div (.atom entry1353) (.mul expr13 (.arg (.name .m))))
def expr7902 : Term Entry := (.sub (.sub (.mul (.add (.arg (.name .Cu)) (.atom entry1348)) expr7851) (.mul (.arg (.name .Cu)) (.atom entry1348))) expr7896)
def traceRows2062 : List (Term Entry) := [
  expr7851, expr7853,
  expr7855, expr7861,
  (.sub expr7867 expr7851), (.mul (.sub expr7851 expr7869) expr7871),
  expr7873, expr7874,
  (.mul expr7875 expr7876), expr7878,
  (.sub expr7867 (.atom entry1359)), (.mul expr7880 expr7881),
  expr7887, expr7891,
  (.sub (.sub (.mul (.add expr7867 (.atom entry1348)) expr7851) (.mul expr7867 (.atom entry1348))) expr7896), expr7902,
  (.sub (.mul expr7871 (.sub expr7851 expr7869)) (.div expr7887 (.mul expr13 (.arg (.name .m))))), (.atom entry1360),
  (.sub .one (.atom entry1360)), (.atom entry1361),
  (.sub .one (.atom entry1361)), (.atom entry1349),
  (.sub .one (.atom entry1349)), (.atom entry1350)]
def expr7929 : Term Entry := (.add (.mul (.sub .one (.arg (.name .Bt))) (.atom entry1360)) (.mul (.arg (.name .Bt)) (.atom entry1361)))
def expr7933 : Term Entry := (.sub expr7929 (.arg (.name .baseRate)))
def expr7935 : Term Entry := (.sub (.arg (.name .highRate)) expr7929)
def expr7942 : Term Entry := (.div (.sub .one (.arg (.name .B))) (.sub .one (.arg (.name .b))))
def expr7945 : Term Entry := (.mul (.sub .one (.arg (.name .E))) (.atom entry1360))
def expr7948 : Term Entry := (.mul (.sub .one (.arg (.name .b))) (.sub (.atom entry416) (.arg (.name .eStar))))
def expr7953 : Term Entry := (.div (.mul (.arg (.name .B)) expr220) (.arg (.name .b)))
def expr7955 : Term Entry := (.mul (.arg (.name .E)) (.atom entry1361))
def expr7960 : Term Entry := (.mul (.div (.sub .one (.arg (.name .b))) (.arg (.name .b))) (.arg (.name .E)))
def expr7961 : Term Entry := (.mul expr7960 (.atom entry1349))
def expr7962 : Term Entry := (.sub (.sub expr7945 expr7948) expr7961)
def expr7973 : Term Entry := (.mul (.arg (.name .T1)) (.atom entry1350))
def expr7974 : Term Entry := (.sub (.add expr7955 expr7948) expr7973)
def traceRows2086 : List (Term Entry) := [
  (.sub .one (.atom entry1350)), (.atom entry1336),
  (.sub .one (.atom entry1336)), (.atom entry1337),
  (.sub .one (.atom entry1337)), (.sub (.atom entry1336) (.atom entry1349)),
  (.sub (.atom entry1349) (.mul (.div .one (.arg (.name .m))) (.atom entry1336))), (.sub (.atom entry1337) (.atom entry1350)),
  (.sub (.atom entry1350) (.mul (.div .one (.arg (.name .m))) (.atom entry1337))), (.sub (.atom entry1337) (.atom entry1336)),
  (.sub expr7929 (.arg (.name .piMin))), (.mul expr7933 expr7935),
  (.mul expr7853 expr7871), (.add (.add (.mul (.div .one (.arg (.name .r))) (.sub (.mul (.mul expr13 (.arg (.name .m))) expr7851) (.mul (.mul expr13 (.arg (.name .m))) expr7867))) (.mul expr7942 (.sub expr7945 expr7948))) (.mul (.mul expr217 expr7953) (.add expr7955 expr7948))),
  (.mul expr7962 .one), (.mul expr7962 expr7714),
  (.mul expr7962 expr7737), (.mul expr7962 expr7782),
  (.mul expr7962 expr7805), (.mul expr7962 expr7871),
  (.mul expr7962 expr7851), (.mul expr7962 expr7933),
  (.mul expr7962 expr7935), (.mul expr7974 .one)]
def expr7992 : Term Entry := (.sub (.mul (.mul expr13 (.arg (.name .m))) (.sub expr7867 expr7851)) (.add (.mul expr7942 (.sub (.mul (.nat 2) (.sub expr7945 expr7948)) expr7961)) (.mul expr7953 (.sub (.mul (.nat 2) (.add expr7955 expr7948)) expr7973))))
def expr8002 : Term Entry := (.sub (.atom entry1360) (.atom entry1361))
def traceRows2110 : List (Term Entry) := [
  (.mul expr7974 expr7714), (.mul expr7974 expr7737),
  (.mul expr7974 expr7782), (.mul expr7974 expr7805),
  (.mul expr7974 expr7871), (.mul expr7974 expr7851),
  (.mul expr7974 expr7933), (.mul expr7974 expr7935),
  (.mul expr7992 .one), (.mul expr7992 expr7714),
  (.mul expr7992 expr7737), (.mul expr7992 expr7782),
  (.mul expr7992 expr7805), (.mul expr7992 expr7871),
  (.mul expr7992 expr7851), (.mul expr7992 expr7933),
  (.mul expr7992 expr7935), (.mul expr8002 .one),
  (.mul expr8002 expr7714), (.mul expr8002 expr7737),
  (.mul expr8002 expr7782), (.mul expr8002 expr7805),
  (.mul expr8002 expr7871), (.mul expr8002 expr7851)]
def expr8012 : Term Entry := (.sub (.atom entry1350) (.atom entry1349))
def traceRows2134 : List (Term Entry) := [
  (.mul expr8002 expr7933), (.mul expr8002 expr7935),
  (.mul expr8012 .one), (.mul expr8012 expr7714),
  (.mul expr8012 expr7737), (.mul expr8012 expr7782),
  (.mul expr8012 expr7805), (.mul expr8012 expr7871),
  (.mul expr8012 expr7851), (.mul expr8012 expr7933),
  (.mul expr8012 expr7935), (.mul expr7933 .one),
  (.mul expr7933 expr7714), (.mul expr7933 expr7737),
  (.mul expr7933 expr7782), (.mul expr7933 expr7805),
  (.mul expr7933 expr7871), (.mul expr7933 expr7851),
  (.mul expr7933 expr7933), (.mul expr7933 expr7935),
  (.mul expr7935 .one), (.mul expr7935 expr7714),
  (.mul expr7935 expr7737), (.mul expr7935 expr7782)]
def expr8039 : Term Entry := (.sub (.atom entry1360) (.arg (.name .baseRate)))
def expr8050 : Term Entry := (.sub (.div (.arg (.name .highRate)) (.sub .one (.arg (.name .Bt)))) (.atom entry1360))
def expr8060 : Term Entry := (.sub (.sub .one (.atom entry1360)) (.atom entry1336))
def traceRows2158 : List (Term Entry) := [
  (.mul expr7935 expr7805), (.mul expr7935 expr7871),
  (.mul expr7935 expr7851), (.mul expr7935 expr7933),
  (.mul expr7935 expr7935), (.mul expr8039 .one),
  (.mul expr8039 expr7714), (.mul expr8039 expr7737),
  (.mul expr8039 expr7782), (.mul expr8039 expr7805),
  (.mul expr8039 expr7871), (.mul expr8039 expr7851),
  (.mul expr8039 expr7933), (.mul expr8039 expr7935),
  (.mul expr8050 .one), (.mul expr8050 expr7714),
  (.mul expr8050 expr7737), (.mul expr8050 expr7782),
  (.mul expr8050 expr7805), (.mul expr8050 expr7871),
  (.mul expr8050 expr7851), (.mul expr8050 expr7933),
  (.mul expr8050 expr7935), (.mul expr8060 .one)]
def expr8070 : Term Entry := (.sub (.sub .one (.atom entry1361)) (.atom entry1337))
def traceRows2182 : List (Term Entry) := [
  (.mul expr8060 expr7714), (.mul expr8060 expr7737),
  (.mul expr8060 expr7782), (.mul expr8060 expr7805),
  (.mul expr8060 expr7871), (.mul expr8060 expr7851),
  (.mul expr8060 expr7933), (.mul expr8060 expr7935),
  (.mul expr8070 .one), (.mul expr8070 expr7714),
  (.mul expr8070 expr7737), (.mul expr8070 expr7782),
  (.mul expr8070 expr7805), (.mul expr8070 expr7871),
  (.mul expr8070 expr7851), (.mul expr8070 expr7933),
  (.mul expr8070 expr7935), (.mul expr7871 .one),
  (.mul expr7871 expr7714), (.mul expr7871 expr7737),
  (.mul expr7871 expr7782), (.mul expr7871 expr7805),
  (.mul expr7871 expr7871), (.mul expr7871 expr7851)]
def expr8091 : Term Entry := (.mul expr7953 (.arg (.name .T1)))
def expr8095 : Term Entry := (.sub expr7874 (.div (.add (.mul (.mul expr7942 expr7960) (.atom entry1336)) (.mul expr8091 (.atom entry1337))) (.mul expr13 (.arg (.name .m)))))
def expr8107 : Term Entry := (.sub (.add expr7945 expr7955) (.arg (.name .awayMin)))
def expr8125 : Term Entry := (.mul (.sub (.arg (.name .m)) .one) .zero)
def expr8143 : Term Entry := (.add (.mul (.sub .one (.arg (.name .Bt))) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.pow (.arg (.name .dm)) 1))) (.atom entry1349)) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.pow (.arg (.name .dm)) 1)) .one) expr8125) (.atom entry1336))) (.sub (.arg (.name .m)) .one))) (.mul (.arg (.name .Bt)) (.div (.add (.mul (.mul (.arg (.name .m)) (.sub .one (.pow (.arg (.name .fm)) 1))) (.atom entry1350)) (.mul (.sub (.sub (.mul (.arg (.name .m)) (.pow (.arg (.name .fm)) 1)) .one) expr8125) (.atom entry1337))) (.sub (.arg (.name .m)) .one))))
def expr8148 : Term Entry := (.sub (.arg (.name .Bt)) (.mul (.add .one (.div (.div .one (.arg (.name .m))) (.nat 2))) (.atom entry1347)))
def expr8151 : Term Entry := (.div (.arg (.name .E)) (.mul (.add (.arg (.name .m)) .one) (.arg (.name .b))))
def expr8155 : Term Entry := (.sub .one (.mul (.mul (.arg (.name .B)) (.div .one (.arg (.name .m)))) (.div .one (.arg (.name .r)))))
def expr8157 : Term Entry := (.sub expr7867 (.mul (.div expr8151 expr13) expr8155))
def expr8161 : Term Entry := (.mul (.div expr8151 expr13) (.div (.sub .one (.arg (.name .b))) (.sub .one (.arg (.name .fk)))))
def expr8164 : Term Entry := (.div (.sub .one (.arg (.name .bt))) (.arg (.name .bt)))
def expr8167 : Term Entry := (.mul (.arg (.name .m)) (.sub .one (.arg (.name .newUpper))))
def expr8172 : Term Entry := (.mul (.add (.arg (.name .m)) .one) (.sub (.arg (.name .r)) .one))
def expr8174 : Term Entry := (.sub .one (.div (.arg (.rank .prev)) expr8172))
def expr8175 : Term Entry := (.div (.sub (.mul .one (.atom entry1349)) .zero) expr8174)
def expr8181 : Term Entry := (.sub (.sub (.mul (.arg (.name .m)) (.arg (.name .newUpper))) .one) (.mul (.sub (.arg (.name .m)) .one) (.arg (.name .dk))))
def expr8184 : Term Entry := (.div (.sub (.add (.atom entry1336) expr8174) .one) expr8174)
def expr8192 : Term Entry := (.mul (.arg (.name .m)) (.sub .one (.arg (.name .newLower))))
def expr8197 : Term Entry := (.sub .one (.div (.arg (.rank .two)) expr8172))
def expr8198 : Term Entry := (.div (.sub (.mul .one (.atom entry1350)) .zero) expr8197)
def expr8203 : Term Entry := (.sub (.sub (.mul (.arg (.name .m)) (.arg (.name .newLower))) .one) (.mul (.sub (.arg (.name .m)) .one) (.arg (.name .fk))))
def expr8206 : Term Entry := (.div (.sub (.add (.atom entry1337) expr8197) .one) expr8197)
def expr8214 : Term Entry := (.sub (.add expr8157 (.mul expr8161 (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8175) (.mul expr8181 (.mul .one expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8198) (.mul expr8203 (.mul .one expr8206))) (.sub (.arg (.name .m)) .one))))) (.atom entry1359))
def traceRows2206 : List (Term Entry) := [
  (.mul expr7871 expr7933), (.mul expr7871 expr7935),
  (.mul expr8095 .one), (.mul expr8095 expr7714),
  (.mul expr8095 expr7737), (.mul expr8095 expr7782),
  (.mul expr8095 expr7805), (.mul expr8095 expr7871),
  (.mul expr8095 expr7851), (.mul expr8095 expr7933),
  (.mul expr8095 expr7935), (.mul expr8107 .one),
  (.mul expr8107 expr7714), (.mul expr8107 expr7737),
  (.mul expr8107 expr7782), (.mul expr8107 expr7805),
  (.mul expr8107 expr7871), (.mul expr8107 expr7851),
  (.mul expr8107 expr7933), (.mul expr8107 expr7935),
  (.atom entry1347), (.sub expr8143 (.atom entry1347)),
  expr8148, expr8214]
def expr8221 : Term Entry := (.add expr8157 (.mul expr8161 (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8175)) (.mul (.sub .one (.arg (.name .fk))) expr8198))))
def expr8224 : Term Entry := (.sub (.atom entry1338) (.atom entry1351))
def expr8226 : Term Entry := (.sub (.atom entry1339) (.atom entry1352))
def expr8230 : Term Entry := (.div expr8172 (.arg (.name .r)))
def expr8234 : Term Entry := (.div expr8172 (.arg (.rank .prev)))
def expr8243 : Term Entry := (.sub (.atom entry34) (.atom entry47))
def expr8247 : Term Entry := (.sub (.atom entry246) (.atom entry259))
def expr8251 : Term Entry := (.sub (.sub (.mul expr7867 expr8224) expr8226) (.add (.mul expr8151 (.sub (.mul expr8155 (.div expr8224 expr13)) (.add (.mul (.sub .one (.arg (.name .B))) (.mul expr8230 (.atom entry72))) (.mul (.mul (.arg (.name .B)) expr220) (.mul expr8234 (.atom entry92)))))) (.add (.mul (.mul expr7942 expr7960) expr8243) (.mul expr8091 expr8247))))
def expr8255 : Term Entry := (.div (.sub (.mul (.div expr8224 expr13) (.atom entry1349)) expr8243) expr8174)
def expr8260 : Term Entry := (.div (.sub (.mul (.div expr8224 expr13) (.atom entry1350)) expr8247) expr8197)
def expr8265 : Term Entry := (.add (.mul (.sub .one (.arg (.name .fk))) (.mul expr8230 (.atom entry72))) (.mul (.arg (.name .fk)) (.mul expr8234 (.atom entry92))))
def expr8267 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.mul (.sub .one (.arg (.name .dk))) expr8255)) (.mul (.sub .one (.arg (.name .fk))) expr8260)) expr8265))
def expr8282 : Term Entry := (.mul expr13 (.sub (.add (.mul expr8164 (.div (.add (.mul expr8167 expr8255) (.mul expr8181 (.mul (.div expr8224 expr13) expr8184))) (.sub (.arg (.name .m)) .one))) (.div (.add (.mul expr8192 expr8260) (.mul expr8203 (.mul (.div expr8224 expr13) expr8206))) (.sub (.arg (.name .m)) .one))) expr8265))
def expr8288 : Term Entry := (.div (.div expr8226 expr13) expr8172)
def expr8289 : Term Entry := (.div (.mul expr8230 (.atom entry72)) expr8172)
def expr8292 : Term Entry := (.mul (.arg (.name .r)) (.sub (.div (.mul expr8230 (.atom entry73)) expr8172) (.mul expr8288 expr8289)))
def expr8293 : Term Entry := (.add (.atom entry1359) (.mul (.neg expr7858) expr7851))
def expr8299 : Term Entry := (.div (.div expr7888 expr13) expr8172)
def expr8302 : Term Entry := (.mul (.arg (.name .r)) (.sub (.div (.mul expr8230 (.atom entry74)) expr8172) (.mul expr8299 expr8289)))
def expr8305 : Term Entry := (.add (.neg (.arg (.name .Ju))) (.mul (.neg expr7858) expr7851))
def expr8317 : Term Entry := (.div (.mul expr8234 (.sub (.atom entry78) (.atom entry81))) expr8172)
def expr8320 : Term Entry := (.mul (.arg (.rank .prev)) (.sub (.div (.mul expr8234 (.sub (.atom entry79) (.atom entry82))) expr8172) (.mul expr8288 expr8317)))
def expr8329 : Term Entry := (.mul (.arg (.rank .prev)) (.sub (.div (.mul expr8234 (.sub (.atom entry80) (.atom entry83))) expr8172) (.mul expr8299 expr8317)))
def expr8339 : Term Entry := (.div (.mul expr8234 (.atom entry92)) expr8172)
def expr8342 : Term Entry := (.mul (.arg (.rank .prev)) (.sub (.div (.mul expr8234 (.atom entry99)) expr8172) (.mul expr8288 expr8339)))
def expr8349 : Term Entry := (.mul (.arg (.rank .prev)) (.sub (.div (.mul expr8234 (.atom entry103)) expr8172) (.mul expr8299 expr8339)))
def expr8353 : Term Entry := (.div expr8172 (.arg (.rank .two)))
def expr8363 : Term Entry := (.div (.mul expr8353 (.sub (.atom entry119) (.atom entry133))) expr8172)
def expr8366 : Term Entry := (.mul (.arg (.rank .two)) (.sub (.div (.mul expr8353 (.sub (.atom entry126) (.atom entry149))) expr8172) (.mul expr8288 expr8363)))
def expr8375 : Term Entry := (.mul (.arg (.rank .two)) (.sub (.div (.mul expr8353 (.sub (.atom entry130) (.atom entry155))) expr8172) (.mul expr8299 expr8363)))
def expr8388 : Term Entry := (.add (.mul (.mul (.nat 2) expr7869) (.atom entry1358)) (.mul (.mul (.pow (.sub (.arg (.name .Cu)) expr7869) 2) (.mul expr13 (.arg (.name .m)))) expr7851))
def expr8390 : Term Entry := (.mul (.mul expr13 (.arg (.name .m))) (.add .one expr7858))
def expr8393 : Term Entry := (.sub (.atom entry1358) (.mul expr8390 (.pow (.arg (.name .Cu)) 2)))
def expr8398 : Term Entry := (.mul (.mul (.pow (.arg (.name .Cu)) 2) (.mul expr13 (.arg (.name .m)))) expr7851)
def expr8400 : Term Entry := (.sub (.atom entry1358) (.mul (.mul expr13 (.arg (.name .m))) (.pow (.arg (.name .Cu)) 2)))
def expr8411 : Term Entry := (.add (.mul (.mul (.nat 2) (.mul (.neg expr7858) expr7867)) (.atom entry1358)) (.mul (.mul (.pow (.sub expr7867 (.mul (.neg expr7858) expr7867)) 2) (.mul expr13 (.arg (.name .m)))) expr7851))
def expr8414 : Term Entry := (.sub (.atom entry1358) (.mul expr8390 (.pow expr7867 2)))
def traceRows2230 : List (Term Entry) := [
  (.sub expr8221 (.atom entry1359)), (.mul (.div .one (.arg (.name .r))) expr8251),
  (.mul (.div .one (.arg (.name .r))) expr8267), (.mul (.div .one (.arg (.name .r))) expr8282),
  expr8292, (.sub (.mul expr8293 expr8292) expr8302),
  (.sub expr8302 (.mul expr8305 expr8292)), expr8320,
  (.sub (.mul expr8293 expr8320) expr8329), (.sub expr8329 (.mul expr8305 expr8320)),
  (.sub (.mul expr7851 (.atom entry47)) (.atom entry62)), expr8342,
  (.sub (.mul expr8293 expr8342) expr8349), (.sub expr8349 (.mul expr8305 expr8342)),
  expr8366, (.sub (.mul expr8293 expr8366) expr8375),
  (.sub expr8375 (.mul expr8305 expr8366)), (.sub (.mul expr7851 (.atom entry259)) (.atom entry274)),
  (.sub (.add expr8388 (.mul (.atom entry1348) expr8393)) (.atom entry1341)), (.sub (.add expr8398 (.mul (.atom entry1348) expr8400)) (.atom entry1341)),
  (.sub (.add expr8411 (.mul (.atom entry1348) expr8414)) (.atom entry1341)), (.mul expr7873 expr7853),
  (.mul expr7782 expr7875), (.mul expr7782 expr7876)]
def expr8440 : Term Entry := (.sub (.atom entry1341) (.atom entry1354))
def expr8447 : Term Entry := (.pow (.mul (.neg expr7858) expr7851) 2)
def expr8450 : Term Entry := (.add (.sub expr8440 (.mul (.mul (.nat 3) (.mul (.neg expr7858) expr7851)) expr7888)) (.mul (.mul (.nat 2) expr8447) expr8226))
def expr8464 : Term Entry := (.sub (.atom entry1342) (.atom entry1355))
def expr8476 : Term Entry := (.sub (.add (.sub expr8464 (.mul (.mul (.nat 4) (.mul (.neg expr7858) expr7851)) expr8440)) (.mul (.mul (.nat 6) expr8447) expr7888)) (.mul (.mul (.nat 3) (.pow (.mul (.neg expr7858) expr7851) 3)) expr8226))
def expr8484 : Term Entry := (.sub (.sub (.atom entry1181) (.mul (.arg (.name .D)) (.atom entry357))) (.mul (.arg (.name .E)) (.atom entry380)))
def expr8491 : Term Entry := (.sub (.sub (.atom entry1044) (.mul (.arg (.name .D)) (.atom entry291))) (.mul (.arg (.name .E)) (.atom entry314)))
def expr8498 : Term Entry := (.sub (.sub (.atom entry725) (.mul (.arg (.name .E)) (.atom entry91))) (.mul (.arg (.name .T1)) (.atom entry118)))
def expr8504 : Term Entry := (.sub (.sub (.atom entry863) (.mul (.arg (.name .E)) (.atom entry106))) (.mul (.arg (.name .T1)) (.atom entry133)))
def expr8512 : Term Entry := (.sub (.sub (.atom entry711) (.mul (.arg (.name .E)) (.atom entry87))) (.mul (.arg (.name .T1)) (.atom entry114)))
def expr8518 : Term Entry := (.sub (.arg (.name .vHi)) expr7891)
def traceRows2254 : List (Term Entry) := [
  (.mul expr7805 expr7875), (.mul expr7805 expr7876),
  (.sub (.add expr8388 (.mul (.atom entry1359) expr8393)) (.atom entry1341)), (.sub (.add expr8398 (.mul (.atom entry1359) expr8400)) (.atom entry1341)),
  (.sub (.add expr8411 (.mul (.atom entry1359) expr8414)) (.atom entry1341)), (.mul expr7878 (.sub expr7851 (.atom entry1359))),
  (.mul expr7782 expr7880), (.mul expr7782 expr7881),
  (.mul expr7805 expr7880), (.mul expr7805 expr7881),
  (.sub (.mul (.atom entry1359) expr7888) expr8440), (.sub (.mul expr8221 expr7888) expr8440),
  (.add expr8450 (.mul (.arg (.name .Ju)) expr7891)), (.sub (.mul expr7878 expr7891) expr8450),
  (.sub (.add (.mul (.sub (.sub (.atom entry1359) (.arg (.name .Ju))) (.mul (.nat 2) (.mul (.neg expr7858) expr7851))) expr8450) (.mul (.mul expr7878 (.add (.arg (.name .Ju)) (.mul (.neg expr7858) expr7851))) expr7891)) expr8476), (.mul (.mul .one .one) expr8484),
  (.mul (.mul .one .one) expr8491), (.sub (.mul (.mul .one .one) expr8498) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul (.mul .one .one) expr8504)) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one .one) expr8512))))),
  (.mul expr8518 expr7891), (.mul (.sub expr8518 (.mul expr8390 (.pow expr7851 2))) expr7891),
  (.mul (.mul expr7871 expr7853) expr7891), (.mul expr7935 expr7891),
  (.mul expr7933 expr7891), (.mul expr7902 expr7891)]

#print axioms traceRows2254
end Erdos1020.Slice.Traces.Moments.Code
