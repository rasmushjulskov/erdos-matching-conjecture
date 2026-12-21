import Erdos1020General.CodeLookup16

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr9 : Term Entry := (.sub (.arg (.name .N)) (.arg (.name .r)))
def expr13 : Term Entry := (.div (.mul (.arg (.name .r)) expr9) (.mul (.arg (.name .N)) (.sub (.arg (.name .N)) .one)))
def expr21 : Term Entry := (.sub (.arg (.name .B)) (.arg (.name .b)))
def expr27 : Term Entry := (.mul (.arg (.name .rho)) (.arg (.name .b)))
def expr28 : Term Entry := (.div (.mul (.neg expr21) (.sub .one (.atom entry416))) expr27)
def expr30 : Term Entry := (.mul expr28 (.arg (.name .fac)))
def expr34 : Term Entry := (.sub (.mul expr30 (.atom entry1339)) (.div (.atom entry1340) (.arg (.name .rho))))
def expr47 : Term Entry := (.add (.div (.add (.sub (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry725)) (.atom entry718)) (.mul (.atom entry863) expr34)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry868)) (.atom entry1009)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one)) .zero)
def expr62 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry808)) (.atom entry777)) (.arg (.name .m)))
def expr63 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr62)
def expr73 : Term Entry := (.div (.add (.sub (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry718)) (.atom entry715)) (.mul (.atom entry808) expr34)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.sub (.add (.atom entry777) expr63) (.mul (.atom entry808) (.atom entry871)))) (.atom entry1320)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one))
def expr81 : Term Entry := (.sub (.mul expr30 (.atom entry1340)) (.div (.atom entry1341) (.arg (.name .rho))))
def expr91 : Term Entry := (.add (.div (.add (.sub (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry725)) (.atom entry722)) (.mul (.atom entry863) expr81)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry869)) (.atom entry1010)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one)) .zero)
def expr107 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry777)) (.atom entry759)) (.arg (.name .m)))
def expr108 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr107)
def expr117 : Term Entry := (.div (.add (.sub (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry715)) (.atom entry713)) (.mul (.atom entry777) expr34)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.sub (.add (.atom entry759) expr108) (.mul (.atom entry777) (.atom entry871)))) (.atom entry1321)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one))
def expr126 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry808)) (.atom entry815)) (.arg (.name .m)))
def expr127 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr126)
def expr137 : Term Entry := (.div (.add (.sub (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry718)) (.atom entry720)) (.mul (.atom entry808) expr81)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.sub (.add (.atom entry815) expr127) (.mul (.atom entry808) (.atom entry872)))) (.atom entry1325)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one))
def expr155 : Term Entry := (.add (.div (.add (.sub (.sub (.mul (.div (.atom entry1341) expr13) (.atom entry725)) (.atom entry723)) (.mul (.atom entry863) (.sub (.mul expr30 (.atom entry1341)) (.div (.atom entry1342) (.arg (.name .rho)))))) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry870)) (.atom entry1011)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one)) .zero)
def expr158 : Term Entry := (.add expr117 (.add expr137 (.add expr137 expr155)))
def expr176 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry833)) (.atom entry791)) (.arg (.name .m)))
def expr177 : Term Entry := (.mul (.div .one (.arg (.name .r))) expr176)
def expr187 : Term Entry := (.add (.div (.add (.sub (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry722)) (.atom entry716)) (.mul (.atom entry833) expr34)) (.div (.sub (.mul (.sub .one (.arg (.name .B))) (.sub (.add (.atom entry791) expr177) (.mul (.atom entry833) (.atom entry871)))) (.atom entry1296)) (.arg (.name .b)))) (.sub (.arg (.name .m)) .one)) expr155)
def eqRows0 : List (Term Entry) := [
  (.sub (.sub (.atom entry1174) (.atom entry718)) (.mul (.div .one (.arg (.name .r))) (.add .zero expr47))), (.sub (.sub (.atom entry1171) (.atom entry715)) (.mul (.div .one (.arg (.name .r))) (.add .zero (.add expr73 (.add expr73 expr91))))),
  (.sub (.sub (.atom entry1169) (.atom entry713)) (.mul (.div .one (.arg (.name .r))) (.add .zero (.add expr117 (.add expr117 (.add expr137 expr158)))))), (.sub (.sub (.atom entry1172) (.atom entry716)) (.mul (.div .one (.arg (.name .r))) (.add .zero (.add expr137 expr187)))),
  (.sub (.sub (.atom entry1178) (.atom entry722)) (.mul (.div .one (.arg (.name .r))) (.add .zero expr91))), (.sub (.sub (.atom entry1179) (.atom entry723)) (.mul (.div .one (.arg (.name .r))) (.add .zero expr155)))]
def eqRows : List (Term Entry) :=
  eqRows0
def expr202 : Term Entry := (.pow (.sub .one (.arg (.name .B))) 2)
def expr205 : Term Entry := (.add (.sub .one (.arg (.name .b))) (.mul (.arg (.name .b)) (.atom entry416)))
def expr207 : Term Entry := (.mul expr205 (.sub .one expr205))
def expr211 : Term Entry := (.mul (.mul (.nat 2) (.sub .one (.arg (.name .B)))) (.arg (.name .B)))
def expr212 : Term Entry := (.mul (.sub .one (.arg (.name .b))) (.sub .one (.atom entry416)))
def expr213 : Term Entry := (.mul expr212 (.sub .one expr205))
def expr217 : Term Entry := (.sub .one (.div .one (.arg (.name .r))))
def expr220 : Term Entry := (.sub .one (.mul (.div .one (.arg (.name .m))) (.div .one (.arg (.name .r)))))
def expr224 : Term Entry := (.mul (.mul (.mul expr217 expr220) expr212) (.sub .one expr212))
def expr229 : Term Entry := (.mul (.pow (.arg (.name .b)) 2) (.atom entry1358))
def expr236 : Term Entry := (.div (.sub (.mul (.arg (.name .b)) (.atom entry1239)) (.mul (.arg (.name .B)) (.atom entry492))) (.sub .one (.arg (.name .B))))
def expr259 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub expr187 (.add expr137 expr155)))
def expr263 : Term Entry := (.mul (.arg (.name .Cu)) (.arg (.name .Cu)))
def expr271 : Term Entry := (.mul (.arg (.name .Ju)) (.arg (.name .Ju)))
def expr277 : Term Entry := (.mul (.mul (.nat 2) (.arg (.name .Ju))) (.arg (.name .Cu)))
def expr279 : Term Entry := (.sub (.arg (.name .Cu)) (.arg (.name .Ju)))
def baseRows6 : List (Term Entry) := [
  (.sub (.add (.add (.mul expr202 expr207) (.mul expr211 expr213)) (.mul (.pow (.arg (.name .B)) 2) expr224)) expr229), expr236,
  (.sub (.sub expr229 (.mul (.div (.nat 3) (.nat 400)) (.div .one (.arg (.name .m))))) (.mul (.div (.nat 11) (.nat 100)) (.atom entry416))), (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry1181)) (.mul expr27 (.atom entry1290))),
  (.sub (.mul (.sub .one (.arg (.name .B))) (.atom entry1044)) (.mul expr27 (.atom entry1153))), (.sub (.sub (.atom entry1179) expr155) (.mul (.nat 3) expr259)),
  (.add (.sub (.mul expr263 (.sub (.atom entry1174) expr47)) (.mul (.arg (.name .Cu)) (.sub (.atom entry1178) expr91))) expr259), (.add (.add (.mul expr271 (.sub (.atom entry1174) expr47)) (.mul (.arg (.name .Ju)) (.sub (.atom entry1178) expr91))) expr259),
  (.sub (.add (.mul expr277 (.sub (.atom entry1174) expr47)) (.mul expr279 (.sub (.atom entry1178) expr91))) (.mul (.nat 2) expr259)), (.sub expr212 (.div (.nat 33) (.nat 125)))]
def baseRows : List (Term Entry) :=
  baseRows6
def expr292 : Term Entry := (.div (.sub (.sub expr229 (.mul expr211 expr236)) (.mul (.pow (.arg (.name .B)) 2) (.atom entry492))) expr202)
def expr294 : Term Entry := (.div (.add expr292 expr292) (.nat 2))
def expr296 : Term Entry := (.div (.add expr236 expr236) (.nat 2))
def expr298 : Term Entry := (.div (.add (.atom entry492) (.atom entry492)) (.nat 2))
def expr308 : Term Entry := (.sub (.div (.sub (.mul (.arg (.name .b)) (.sub (.atom entry649) (.mul expr28 (.atom entry697)))) (.mul (.arg (.name .B)) (.atom entry637))) (.sub .one (.arg (.name .B)))) expr292)
def expr312 : Term Entry := (.add expr308 (.mul (.arg (.name .lo)) (.sub expr207 expr292)))
def expr314 : Term Entry := (.div (.add expr312 expr312) (.nat 2))
def expr317 : Term Entry := (.mul (.arg (.name .lo)) (.sub expr213 expr236))
def expr327 : Term Entry := (.sub (.div (.sub (.mul (.arg (.name .b)) (.sub (.atom entry1181) (.mul expr28 (.atom entry1286)))) (.mul (.arg (.name .B)) (.atom entry1167))) (.sub .one (.arg (.name .B)))) expr236)
def expr330 : Term Entry := (.div (.add (.add (.sub (.atom entry637) expr236) expr317) (.add expr327 expr317)) (.nat 2))
def expr331 : Term Entry := (.sub (.atom entry1167) (.atom entry492))
def expr334 : Term Entry := (.add expr331 (.mul (.arg (.name .lo)) (.sub expr224 (.atom entry492))))
def expr336 : Term Entry := (.div (.add expr334 expr334) (.nat 2))
def expr339 : Term Entry := (.sub (.mul (.arg (.name .hi)) (.sub expr207 expr292)) expr308)
def expr341 : Term Entry := (.div (.add expr339 expr339) (.nat 2))
def expr342 : Term Entry := (.mul (.arg (.name .hi)) (.sub expr213 expr236))
def expr346 : Term Entry := (.div (.add (.sub expr342 (.sub (.atom entry637) expr236)) (.sub expr342 expr327)) (.nat 2))
def expr348 : Term Entry := (.sub (.mul (.arg (.name .hi)) (.sub expr224 (.atom entry492))) expr331)
def expr350 : Term Entry := (.div (.add expr348 expr348) (.nat 2))
def expr351 : Term Entry := (.sub (.arg (.name .hi)) (.arg (.name .lo)))
def expr353 : Term Entry := (.mul (.arg (.name .lo)) (.arg (.name .hi)))
def expr365 : Term Entry := (.div (.sub (.mul (.arg (.name .b)) (.atom entry874)) (.mul (.arg (.name .B)) (.atom entry873))) (.sub .one (.arg (.name .B))))
def expr371 : Term Entry := (.sub (.div (.sub (.sub (.mul (.pow (.arg (.name .b)) 2) (.sub (.atom entry875) (.pow expr28 2))) (.mul expr211 expr365)) (.mul (.pow (.arg (.name .B)) 2) (.atom entry873))) expr202) expr292)
def expr372 : Term Entry := (.sub (.add (.mul expr351 expr308) (.mul expr353 (.sub expr207 expr292))) expr371)
def expr376 : Term Entry := (.mul expr353 (.sub expr213 expr236))
def expr388 : Term Entry := (.sub (.atom entry873) (.atom entry492))
def expr389 : Term Entry := (.sub (.add (.mul expr351 expr331) (.mul expr353 (.sub expr224 (.atom entry492)))) expr388)
def baseBlocks16 : List (Term Entry) := [
  expr294, expr296,
  expr298, expr314,
  expr330, expr336,
  expr341, expr346,
  expr350, (.div (.add expr372 expr372) (.nat 2)),
  (.div (.add (.sub (.add (.mul expr351 (.sub (.atom entry637) expr236)) expr376) (.sub expr365 expr236)) (.sub (.add (.mul expr351 expr327) expr376) (.sub expr365 expr236))) (.nat 2)), (.div (.add expr389 expr389) (.nat 2)),
  (.div (.add (.sub expr207 expr292) (.sub expr207 expr292)) (.nat 2)), (.div (.add (.sub expr213 expr236) (.sub expr213 expr236)) (.nat 2)),
  (.div (.add (.sub expr224 (.atom entry492)) (.sub expr224 (.atom entry492))) (.nat 2)), (.div (.add expr308 expr308) (.nat 2)),
  (.div (.add expr327 expr327) (.nat 2)), (.div (.add expr371 expr371) (.nat 2)),
  (.div (.add (.sub (.atom entry637) expr236) (.sub (.atom entry637) expr236)) (.nat 2)), (.div (.add expr331 expr331) (.nat 2)),
  (.div (.add (.sub expr365 expr236) (.sub expr365 expr236)) (.nat 2)), (.div (.add expr388 expr388) (.nat 2)),
  (.div (.add (.atom entry417) (.atom entry417)) (.nat 2)), (.div (.add (.atom entry418) (.atom entry418)) (.nat 2))]
def baseBlocks40 : List (Term Entry) := [
  (.div (.add (.atom entry419) (.atom entry419)) (.nat 2)), (.div (.add (.atom entry443) (.atom entry443)) (.nat 2)),
  (.div (.add (.atom entry444) (.atom entry444)) (.nat 2)), (.div (.add (.atom entry445) (.atom entry445)) (.nat 2)),
  (.div (.add (.atom entry447) (.atom entry447)) (.nat 2)), (.div (.add (.atom entry448) (.atom entry448)) (.nat 2)),
  (.div (.add (.atom entry449) (.atom entry449)) (.nat 2)), (.div (.add (.atom entry451) (.atom entry451)) (.nat 2)),
  (.div (.add (.atom entry452) (.atom entry452)) (.nat 2)), (.div (.add (.atom entry453) (.atom entry453)) (.nat 2)),
  (.div (.add (.atom entry454) (.atom entry454)) (.nat 2)), (.div (.add (.atom entry456) (.atom entry456)) (.nat 2)),
  (.div (.add (.atom entry457) (.atom entry457)) (.nat 2)), (.div (.add (.atom entry458) (.atom entry458)) (.nat 2)),
  (.div (.add (.atom entry459) (.atom entry459)) (.nat 2)), (.div (.add (.atom entry460) (.atom entry460)) (.nat 2)),
  (.div (.add (.atom entry462) (.atom entry462)) (.nat 2)), (.div (.add (.atom entry463) (.atom entry463)) (.nat 2)),
  (.div (.add (.atom entry464) (.atom entry464)) (.nat 2)), (.div (.add (.atom entry465) (.atom entry465)) (.nat 2)),
  (.div (.add (.atom entry466) (.atom entry466)) (.nat 2)), (.div (.add (.atom entry467) (.atom entry467)) (.nat 2)),
  (.div (.add (.atom entry469) (.atom entry469)) (.nat 2)), (.div (.add (.atom entry470) (.atom entry470)) (.nat 2))]
def baseBlocks64 : List (Term Entry) := [
  (.div (.add (.atom entry471) (.atom entry471)) (.nat 2)), (.div (.add (.atom entry472) (.atom entry472)) (.nat 2)),
  (.div (.add (.atom entry473) (.atom entry473)) (.nat 2)), (.div (.add (.atom entry474) (.atom entry474)) (.nat 2)),
  (.div (.add (.atom entry475) (.atom entry475)) (.nat 2)), (.div (.add (.atom entry477) (.atom entry477)) (.nat 2)),
  (.div (.add (.atom entry478) (.atom entry478)) (.nat 2)), (.div (.add (.atom entry479) (.atom entry479)) (.nat 2)),
  (.div (.add (.atom entry480) (.atom entry480)) (.nat 2)), (.div (.add (.atom entry481) (.atom entry481)) (.nat 2)),
  (.div (.add (.atom entry482) (.atom entry482)) (.nat 2)), (.div (.add (.atom entry483) (.atom entry483)) (.nat 2)),
  (.div (.add (.atom entry484) (.atom entry484)) (.nat 2)), (.div (.add (.atom entry486) (.atom entry486)) (.nat 2)),
  (.div (.add (.atom entry487) (.atom entry487)) (.nat 2)), (.div (.add (.atom entry488) (.atom entry488)) (.nat 2)),
  (.div (.add (.atom entry489) (.atom entry489)) (.nat 2)), (.div (.add (.atom entry490) (.atom entry490)) (.nat 2)),
  (.div (.add (.atom entry491) (.atom entry491)) (.nat 2)), (.div (.add (.atom entry420) (.atom entry420)) (.nat 2)),
  (.div (.add (.atom entry421) (.atom entry421)) (.nat 2)), (.div (.add (.atom entry423) (.atom entry423)) (.nat 2)),
  (.div (.add (.atom entry425) (.atom entry425)) (.nat 2)), (.div (.add (.atom entry426) (.atom entry426)) (.nat 2))]
def expr612 : Term Entry := (.sub (.atom entry1308) (.atom entry446))
def expr619 : Term Entry := (.sub (.sub (.add (.atom entry1286) (.mul expr202 (.atom entry1149))) (.mul (.atom entry1016) (.atom entry1016))) (.atom entry446))
def expr621 : Term Entry := (.add expr612 (.mul (.arg (.name .lo)) expr619))
def expr626 : Term Entry := (.sub (.atom entry1309) (.atom entry450))
def expr634 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry863)) (.atom entry740)) (.arg (.name .m)))) .zero)
def expr637 : Term Entry := (.sub (.sub expr634 (.mul (.atom entry863) (.atom entry1016))) (.atom entry450))
def expr642 : Term Entry := (.sub (.sub expr634 (.mul (.atom entry1016) (.atom entry863))) (.atom entry450))
def expr648 : Term Entry := (.sub (.atom entry1310) (.atom entry451))
def expr651 : Term Entry := (.sub (.sub (.atom entry863) (.mul (.atom entry863) (.atom entry863))) (.atom entry451))
def expr653 : Term Entry := (.add expr648 (.mul (.arg (.name .lo)) expr651))
def expr658 : Term Entry := (.sub (.atom entry1311) (.atom entry455))
def expr663 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry808)) (.atom entry733)) (.arg (.name .m))))
def expr667 : Term Entry := (.sub (.sub (.add expr663 .zero) (.mul (.atom entry808) (.atom entry1016))) (.atom entry455))
def expr672 : Term Entry := (.sub (.sub (.add expr663 .zero) (.mul (.atom entry1016) (.atom entry808))) (.atom entry455))
def expr678 : Term Entry := (.sub (.atom entry1312) (.atom entry456))
def expr681 : Term Entry := (.sub (.sub (.atom entry808) (.mul (.atom entry808) (.atom entry863))) (.atom entry456))
def expr686 : Term Entry := (.sub (.sub (.atom entry808) (.mul (.atom entry863) (.atom entry808))) (.atom entry456))
def expr692 : Term Entry := (.sub (.atom entry1313) (.atom entry457))
def expr693 : Term Entry := (.mul (.atom entry808) (.atom entry808))
def expr695 : Term Entry := (.sub (.sub (.atom entry777) expr693) (.atom entry457))
def expr697 : Term Entry := (.add expr692 (.mul (.arg (.name .lo)) expr695))
def expr702 : Term Entry := (.sub (.atom entry1314) (.atom entry461))
def expr707 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry777)) (.atom entry730)) (.arg (.name .m))))
def expr711 : Term Entry := (.sub (.sub (.add expr707 .zero) (.mul (.atom entry777) (.atom entry1016))) (.atom entry461))
def expr716 : Term Entry := (.sub (.sub (.add expr707 .zero) (.mul (.atom entry1016) (.atom entry777))) (.atom entry461))
def expr722 : Term Entry := (.sub (.atom entry1315) (.atom entry462))
def expr725 : Term Entry := (.sub (.sub (.atom entry777) (.mul (.atom entry777) (.atom entry863))) (.atom entry462))
def expr730 : Term Entry := (.sub (.sub (.atom entry777) (.mul (.atom entry863) (.atom entry777))) (.atom entry462))
def baseBlocks88 : List (Term Entry) := [
  (.div (.add (.atom entry427) (.atom entry427)) (.nat 2)), (.div (.add (.atom entry428) (.atom entry428)) (.nat 2)),
  (.div (.add (.atom entry429) (.atom entry429)) (.nat 2)), (.div (.add (.atom entry430) (.atom entry430)) (.nat 2)),
  (.div (.add (.atom entry422) (.atom entry422)) (.nat 2)), (.div (.add (.atom entry431) (.atom entry431)) (.nat 2)),
  (.div (.add (.atom entry432) (.atom entry432)) (.nat 2)), (.div (.add (.atom entry435) (.atom entry435)) (.nat 2)),
  (.div (.add (.atom entry437) (.atom entry437)) (.nat 2)), (.div (.add (.atom entry438) (.atom entry438)) (.nat 2)),
  (.div (.add (.atom entry439) (.atom entry439)) (.nat 2)), (.div (.add (.atom entry440) (.atom entry440)) (.nat 2)),
  (.div (.add (.atom entry441) (.atom entry441)) (.nat 2)), (.div (.add (.atom entry442) (.atom entry442)) (.nat 2)),
  (.div (.add (.atom entry433) (.atom entry433)) (.nat 2)), (.div (.add (.atom entry434) (.atom entry434)) (.nat 2)),
  (.div (.add expr621 expr621) (.nat 2)), (.div (.add (.add expr626 (.mul (.arg (.name .lo)) expr637)) (.add expr626 (.mul (.arg (.name .lo)) expr642))) (.nat 2)),
  (.div (.add expr653 expr653) (.nat 2)), (.div (.add (.add expr658 (.mul (.arg (.name .lo)) expr667)) (.add expr658 (.mul (.arg (.name .lo)) expr672))) (.nat 2)),
  (.div (.add (.add expr678 (.mul (.arg (.name .lo)) expr681)) (.add expr678 (.mul (.arg (.name .lo)) expr686))) (.nat 2)), (.div (.add expr697 expr697) (.nat 2)),
  (.div (.add (.add expr702 (.mul (.arg (.name .lo)) expr711)) (.add expr702 (.mul (.arg (.name .lo)) expr716))) (.nat 2)), (.div (.add (.add expr722 (.mul (.arg (.name .lo)) expr725)) (.add expr722 (.mul (.arg (.name .lo)) expr730))) (.nat 2))]
def expr736 : Term Entry := (.sub (.atom entry1316) (.atom entry463))
def expr737 : Term Entry := (.mul (.atom entry777) (.atom entry808))
def expr739 : Term Entry := (.sub (.sub (.atom entry759) expr737) (.atom entry463))
def expr742 : Term Entry := (.mul (.atom entry808) (.atom entry777))
def expr744 : Term Entry := (.sub (.sub (.atom entry759) expr742) (.atom entry463))
def expr750 : Term Entry := (.sub (.atom entry1317) (.atom entry464))
def expr752 : Term Entry := (.mul (.atom entry777) (.atom entry777))
def expr754 : Term Entry := (.sub (.sub (.atom entry752) expr752) (.atom entry464))
def expr756 : Term Entry := (.add expr750 (.mul (.arg (.name .lo)) expr754))
def expr761 : Term Entry := (.sub (.atom entry1318) (.atom entry468))
def expr764 : Term Entry := (.add (.atom entry1239) (.mul expr202 (.atom entry1102)))
def expr768 : Term Entry := (.sub (.sub expr764 (.mul (.atom entry1013) (.atom entry1016))) (.atom entry468))
def expr773 : Term Entry := (.sub (.sub expr764 (.mul (.atom entry1016) (.atom entry1013))) (.atom entry468))
def expr779 : Term Entry := (.sub (.atom entry1319) (.atom entry469))
def expr782 : Term Entry := (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry863)) (.atom entry808)) (.arg (.name .m)))
def expr785 : Term Entry := (.add expr663 (.add (.mul (.div .one (.arg (.name .r))) expr782) .zero))
def expr788 : Term Entry := (.sub (.sub expr785 (.mul (.atom entry1013) (.atom entry863))) (.atom entry469))
def expr793 : Term Entry := (.sub (.sub expr785 (.mul (.atom entry863) (.atom entry1013))) (.atom entry469))
def expr798 : Term Entry := (.sub (.atom entry1320) (.atom entry470))
def expr800 : Term Entry := (.add expr707 (.add expr63 .zero))
def expr803 : Term Entry := (.sub (.sub expr800 (.mul (.atom entry1013) (.atom entry808))) (.atom entry470))
def expr808 : Term Entry := (.sub (.sub expr800 (.mul (.atom entry808) (.atom entry1013))) (.atom entry470))
def expr813 : Term Entry := (.sub (.atom entry1321) (.atom entry471))
def expr818 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry759)) (.atom entry727)) (.arg (.name .m))))
def expr820 : Term Entry := (.add expr818 (.add expr108 .zero))
def expr823 : Term Entry := (.sub (.sub expr820 (.mul (.atom entry1013) (.atom entry777))) (.atom entry471))
def expr828 : Term Entry := (.sub (.sub expr820 (.mul (.atom entry777) (.atom entry1013))) (.atom entry471))
def expr834 : Term Entry := (.sub (.atom entry1322) (.atom entry472))
def expr838 : Term Entry := (.add (.atom entry1213) (.mul expr202 (.atom entry1076)))
def expr841 : Term Entry := (.sub (.sub expr838 (.mul (.atom entry1013) (.atom entry1013))) (.atom entry472))
def expr843 : Term Entry := (.add expr834 (.mul (.arg (.name .lo)) expr841))
def expr848 : Term Entry := (.sub (.atom entry1323) (.atom entry476))
def expr852 : Term Entry := (.add (.atom entry1261) (.mul expr202 (.atom entry1124)))
def expr856 : Term Entry := (.sub (.sub expr852 (.mul (.atom entry1014) (.atom entry1016))) (.atom entry476))
def expr861 : Term Entry := (.sub (.sub expr852 (.mul (.atom entry1016) (.atom entry1014))) (.atom entry476))
def expr867 : Term Entry := (.sub (.atom entry1324) (.atom entry477))
def expr872 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry833)) (.atom entry738)) (.arg (.name .m))))
def expr875 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry863)) (.atom entry833)) (.arg (.name .m)))
def expr877 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) expr875) .zero)
def expr881 : Term Entry := (.sub (.sub (.add expr872 expr877) (.mul (.atom entry1014) (.atom entry863))) (.atom entry477))
def expr886 : Term Entry := (.sub (.sub (.add expr872 expr877) (.mul (.atom entry863) (.atom entry1014))) (.atom entry477))
def expr891 : Term Entry := (.sub (.atom entry1325) (.atom entry478))
def expr898 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry791)) (.atom entry731)) (.arg (.name .m)))) (.add expr127 .zero))
def expr901 : Term Entry := (.sub (.sub expr898 (.mul (.atom entry1014) (.atom entry808))) (.atom entry478))
def expr906 : Term Entry := (.sub (.sub expr898 (.mul (.atom entry808) (.atom entry1014))) (.atom entry478))
def expr912 : Term Entry := (.sub (.atom entry1326) (.atom entry479))
def expr922 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry777)) (.atom entry812)) (.arg (.name .m)))
def expr924 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) expr922) .zero)
def expr925 : Term Entry := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom entry1338) expr13) (.atom entry771)) (.atom entry728)) (.arg (.name .m)))) expr924)
def expr928 : Term Entry := (.sub (.sub expr925 (.mul (.atom entry1014) (.atom entry777))) (.atom entry479))
def expr933 : Term Entry := (.sub (.sub expr925 (.mul (.atom entry777) (.atom entry1014))) (.atom entry479))
def expr939 : Term Entry := (.sub (.atom entry1327) (.atom entry480))
def expr946 : Term Entry := (.sub (.sub (.add (.atom entry1246) (.mul expr202 (.atom entry1109))) (.mul (.atom entry1014) (.atom entry1013))) (.atom entry480))
def expr955 : Term Entry := (.sub (.sub (.add (.atom entry1225) (.mul expr202 (.atom entry1088))) (.mul (.atom entry1013) (.atom entry1014))) (.atom entry480))
def expr961 : Term Entry := (.sub (.atom entry1328) (.atom entry481))
def expr968 : Term Entry := (.sub (.sub (.add (.atom entry1258) (.mul expr202 (.atom entry1121))) (.mul (.atom entry1014) (.atom entry1014))) (.atom entry481))
def expr970 : Term Entry := (.add expr961 (.mul (.arg (.name .lo)) expr968))
def expr975 : Term Entry := (.sub (.atom entry1329) (.atom entry485))
def expr979 : Term Entry := (.add (.atom entry1273) (.mul expr202 (.atom entry1136)))
def expr983 : Term Entry := (.sub (.sub expr979 (.mul (.atom entry1015) (.atom entry1016))) (.atom entry485))
def expr988 : Term Entry := (.sub (.sub expr979 (.mul (.atom entry1016) (.atom entry1015))) (.atom entry485))

#print axioms expr988
end Erdos1020.Slice.Traces.Moments.Code
