import Erdos1020General.CodeLookup01

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def entry226 : Entry := ⟨(.bin .q 0 0 (.raw [1,1])),(.mul .one (.sub (.mul .one red944) red407)),fun _ _ => by code_refl⟩
def red950 : Term Key := (.mul .one (.sub (.mul .one red933) red411))
def entry227 : Entry := ⟨(.bin .q 0 0 (.raw [1,2])),red950,fun _ _ => by code_refl⟩
def entry228 : Entry := ⟨(.bin .q 0 0 (.raw [1])),(.mul .one (.sub (.mul .one red329) red419)),fun _ _ => by code_refl⟩
def entry229 : Entry := ⟨(.bin .q 0 0 (.raw [2,1,1])),red942,fun _ _ => by code_refl⟩
def entry230 : Entry := ⟨(.bin .q 0 0 (.raw [2,1])),red950,fun _ _ => by code_refl⟩
def entry231 : Entry := ⟨(.bin .q 0 0 (.raw [2,2])),(.mul .one (.sub (.mul .one (.add red907 red910)) red423)),fun _ _ => by code_refl⟩
def entry232 : Entry := ⟨(.bin .q 0 0 (.raw [2])),(.mul .one (.sub (.mul .one red339) red427)),fun _ _ => by code_refl⟩
def entry233 : Entry := ⟨(.bin .q 0 0 (.raw [])),(.mul .one (.sub (.mul .one red320) red389)),fun _ _ => by code_refl⟩
def entry234 : Entry := ⟨(.bin .q 0 0 (.square .J .J)),(.mul .one (.sub red658 red440)),fun _ _ => by code_refl⟩
def entry235 : Entry := ⟨(.bin .q 0 0 (.square .J .U)),(.mul .one (.sub red662 red444)),fun _ _ => by code_refl⟩
def entry236 : Entry := ⟨(.bin .q 0 0 (.square .U .J)),(.mul .one (.sub red662 red444)),fun _ _ => by code_refl⟩
def entry237 : Entry := ⟨(.bin .q 0 0 (.square .U .U)),(.mul .one (.sub red666 red448)),fun _ _ => by code_refl⟩
def entry238 : Entry := ⟨(.bin .q 1 0 (.field .J [1,1])),(.mul .one (.sub red670 red452)),fun _ _ => by code_refl⟩
def entry239 : Entry := ⟨(.bin .q 1 0 (.field .J [1])),(.mul .one (.sub red674 red456)),fun _ _ => by code_refl⟩
def entry240 : Entry := ⟨(.bin .q 1 0 (.field .J [2])),(.mul .one (.sub red678 red460)),fun _ _ => by code_refl⟩
def entry241 : Entry := ⟨(.bin .q 1 0 (.field .J [])),(.mul .one (.sub red682 red464)),fun _ _ => by code_refl⟩
def entry242 : Entry := ⟨(.bin .q 1 0 (.field .U [1,1])),(.mul .one (.sub red686 red468)),fun _ _ => by code_refl⟩
def entry243 : Entry := ⟨(.bin .q 1 0 (.field .U [1])),(.mul .one (.sub red690 red472)),fun _ _ => by code_refl⟩
def entry244 : Entry := ⟨(.bin .q 1 0 (.field .U [2])),(.mul .one (.sub red694 red476)),fun _ _ => by code_refl⟩
def entry245 : Entry := ⟨(.bin .q 1 0 (.field .U [])),(.mul .one (.sub red698 red480)),fun _ _ => by code_refl⟩
def red988 : Term Key := (.add (.mul (.arg (.prob .tail .two 0)) .one) .zero)
def red992 : Term Key := (.sub (.mul .one (.add (.mul red321 red988) .zero)) (.mul .one red484))
def entry246 : Entry := ⟨(.bin .q 1 0 (.raw [0])),(.mul (.mul (.arg (.rank .prev)) .one) red992),fun _ _ => by code_refl⟩
def red1015 : Term Key := (.mul (.arg (.prob .tail .two 3)) red883)
def red1016 : Term Key := (.mul (.arg (.prob .tail .two 3)) red875)
def red1018 : Term Key := (.mul (.arg (.prob .tail .two 2)) red868)
def red1019 : Term Key := (.mul (.arg (.prob .tail .two 2)) red866)
def red1021 : Term Key := (.add (.mul (.arg (.prob .tail .two 1)) (.sub (.mul red307 .one) .zero)) .zero)
def red1025 : Term Key := (.add red1016 (.add red1018 (.add red1019 (.add red1019 red1021))))
def red1005 : Term Key := (.mul (.arg (.prob .tail .two 2)) red871)
def red1007 : Term Key := (.add (.mul (.arg (.prob .tail .two 1)) (.sub (.mul red296 .one) .zero)) .zero)
def red1011 : Term Key := (.add (.mul (.arg (.prob .tail .two 3)) red893) (.add (.mul (.arg (.prob .tail .two 2)) red879) (.add red1005 (.add red1005 red1007))))
def red1000 : Term Key := (.add (.mul (.arg (.prob .tail .two 1)) (.sub (.mul red285 .one) .zero)) .zero)
def red1001 : Term Key := (.add (.mul (.arg (.prob .tail .two 2)) red886) red1000)
def red1039 : Term Key := (.div (.atom Dict.k273) (.mul red272 (.arg (.name .m))))
def red996 : Term Key := (.add (.mul (.arg (.prob .tail .two 1)) (.sub (.mul red273 .one) .zero)) .zero)
def red1041 : Term Key := (.div (.atom Dict.k274) (.mul red272 (.arg (.name .m))))
def red1043 : Term Key := (.add (.mul red1041 red988) .zero)
def red1044 : Term Key := (.add (.mul red1039 red996) red1043)
def red1046 : Term Key := (.add (.mul red341 red1001) (.add (.mul red1039 red996) red1044))
def red1050 : Term Key := (.add (.mul red331 red1011) (.add (.mul red341 red1001) (.add (.mul red341 red1001) (.add (.mul red1039 red996) red1046))))
def red1058 : Term Key := (.add (.mul red321 (.add (.mul (.arg (.prob .tail .two 4)) red898) (.add (.mul (.arg (.prob .tail .two 3)) red889) (.add red1015 (.add red1016 (.add red1015 (.add (.mul (.arg (.prob .tail .two 2)) red877) (.add red1018 (.add red1016 (.add red1018 (.add red1019 red1025))))))))))) (.add (.mul red331 red1011) (.add (.mul red331 red1011) (.add (.mul red341 red1001) (.add (.mul red331 red1011) (.add (.mul red341 red1001) (.add (.mul red341 red1001) (.add (.mul red1039 red996) red1050))))))))
def entry247 : Entry := ⟨(.bin .q 1 0 (.raw [1,1,1,1])),(.mul .one (.sub (.mul .one red1058) red489)),fun _ _ => by code_refl⟩
def red1066 : Term Key := (.add (.mul red1039 red988) .zero)
def red1067 : Term Key := (.add (.mul red341 red996) red1066)
def red1069 : Term Key := (.add (.mul red331 red1001) (.add (.mul red341 red996) red1067))
def entry248 : Entry := ⟨(.bin .q 1 0 (.raw [1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1011) (.add (.mul red331 red1001) (.add (.mul red331 red1001) (.add (.mul red341 red996) red1069))))) red493)),fun _ _ => by code_refl⟩
def red1078 : Term Key := (.mul red331 (.add red1005 red1007))
def red1080 : Term Key := (.add (.mul red341 red1000) red1043)
def red1082 : Term Key := (.add red1078 (.add (.mul red1039 red996) red1080))
def red1089 : Term Key := (.mul .one (.sub (.mul .one (.add (.mul red321 red1025) (.add (.mul red341 red1001) (.add red1078 (.add (.mul red1039 red996) red1082))))) red497))
def entry249 : Entry := ⟨(.bin .q 1 0 (.raw [1,1,2])),red1089,fun _ _ => by code_refl⟩
def red1093 : Term Key := (.add (.mul red341 red988) .zero)
def red1094 : Term Key := (.add (.mul red331 red996) red1093)
def entry250 : Entry := ⟨(.bin .q 1 0 (.raw [1,1])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1001) (.add (.mul red331 red996) red1094))) red501)),fun _ _ => by code_refl⟩
def red1102 : Term Key := (.add (.mul red331 red1000) red1066)
def red1107 : Term Key := (.mul .one (.sub (.mul .one (.add (.mul red321 (.add red1005 red1007)) (.add (.mul red341 red996) red1102))) red505))
def entry251 : Entry := ⟨(.bin .q 1 0 (.raw [1,2])),red1107,fun _ _ => by code_refl⟩
def red1110 : Term Key := (.add (.mul red331 red988) .zero)
def entry252 : Entry := ⟨(.bin .q 1 0 (.raw [1])),(.mul .one (.sub (.mul .one (.add (.mul red321 red996) red1110)) red513)),fun _ _ => by code_refl⟩
def entry253 : Entry := ⟨(.bin .q 1 0 (.raw [2,1,1])),red1089,fun _ _ => by code_refl⟩
def entry254 : Entry := ⟨(.bin .q 1 0 (.raw [2,1])),red1107,fun _ _ => by code_refl⟩
def entry255 : Entry := ⟨(.bin .q 1 0 (.raw [2,2])),(.mul .one (.sub (.mul .one (.add (.mul red321 (.add red1018 red1021)) (.add (.mul red341 red1000) red1080))) red517)),fun _ _ => by code_refl⟩
def entry256 : Entry := ⟨(.bin .q 1 0 (.raw [2])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1000) red1093)) red521)),fun _ _ => by code_refl⟩
def entry257 : Entry := ⟨(.bin .q 1 0 (.raw [3])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1007) red1066)) red525)),fun _ _ => by code_refl⟩
def entry258 : Entry := ⟨(.bin .q 1 0 (.raw [4])),(.mul .one (.sub (.mul .one (.add (.mul red321 red1021) red1043)) red529)),fun _ _ => by code_refl⟩
def entry259 : Entry := ⟨(.bin .q 1 0 (.raw [])),(.mul .one red992),fun _ _ => by code_refl⟩
def entry260 : Entry := ⟨(.bin .q 1 0 (.square .J .J)),(.mul .one (.sub red702 red534)),fun _ _ => by code_refl⟩
def entry261 : Entry := ⟨(.bin .q 1 0 (.square .J .U)),(.mul .one (.sub red706 red538)),fun _ _ => by code_refl⟩
def entry262 : Entry := ⟨(.bin .q 1 0 (.square .U .J)),(.mul .one (.sub red706 red538)),fun _ _ => by code_refl⟩
def entry263 : Entry := ⟨(.bin .q 1 0 (.square .U .U)),(.mul .one (.sub red710 red542)),fun _ _ => by code_refl⟩
def entry264 : Entry := ⟨(.bin .q 1 1 (.field .J [1])),(.mul .one (.sub red714 red546)),fun _ _ => by code_refl⟩
def entry265 : Entry := ⟨(.bin .q 1 1 (.field .J [])),(.mul .one (.sub red718 red550)),fun _ _ => by code_refl⟩
def entry266 : Entry := ⟨(.bin .q 1 1 (.field .U [1])),(.mul .one (.sub red722 red554)),fun _ _ => by code_refl⟩
def entry267 : Entry := ⟨(.bin .q 1 1 (.field .U [])),(.mul .one (.sub red726 red558)),fun _ _ => by code_refl⟩
def entry268 : Entry := ⟨(.bin .q 1 1 (.raw [1,1,1])),(.mul .one (.sub (.mul .one red1050) red562)),fun _ _ => by code_refl⟩
def entry269 : Entry := ⟨(.bin .q 1 1 (.raw [1,1])),(.mul .one (.sub (.mul .one red1069) red566)),fun _ _ => by code_refl⟩
def red1160 : Term Key := (.mul .one (.sub (.mul .one red1082) red570))
def entry270 : Entry := ⟨(.bin .q 1 1 (.raw [1,2])),red1160,fun _ _ => by code_refl⟩
def entry271 : Entry := ⟨(.bin .q 1 1 (.raw [1])),(.mul .one (.sub (.mul .one red1094) red574)),fun _ _ => by code_refl⟩
def entry272 : Entry := ⟨(.bin .q 1 1 (.raw [2,1])),red1160,fun _ _ => by code_refl⟩
def entry273 : Entry := ⟨(.bin .q 1 1 (.raw [2])),(.mul .one (.sub (.mul .one red1102) red578)),fun _ _ => by code_refl⟩
def entry274 : Entry := ⟨(.bin .q 1 1 (.raw [])),(.mul .one (.sub (.mul .one red1110) red586)),fun _ _ => by code_refl⟩
def entry275 : Entry := ⟨(.bin .q 1 2 (.field .J [])),(.mul .one (.sub red730 red590)),fun _ _ => by code_refl⟩
def entry276 : Entry := ⟨(.bin .q 1 2 (.field .U [])),(.mul .one (.sub red734 red594)),fun _ _ => by code_refl⟩
def entry277 : Entry := ⟨(.bin .q 1 2 (.raw [1,1])),(.mul .one (.sub (.mul .one red1046) red598)),fun _ _ => by code_refl⟩
def entry278 : Entry := ⟨(.bin .q 1 2 (.raw [1])),(.mul .one (.sub (.mul .one red1067) red602)),fun _ _ => by code_refl⟩
def entry279 : Entry := ⟨(.bin .q 1 2 (.raw [2])),(.mul .one (.sub (.mul .one red1080) red606)),fun _ _ => by code_refl⟩
def entry280 : Entry := ⟨(.bin .q 1 2 (.raw [])),(.mul .one (.sub (.mul .one red1093) red610)),fun _ _ => by code_refl⟩
def entry281 : Entry := ⟨(.bin .q 1 3 (.raw [1])),(.mul .one (.sub (.mul .one red1044) red614)),fun _ _ => by code_refl⟩
def entry282 : Entry := ⟨(.bin .q 1 3 (.raw [])),(.mul .one (.sub (.mul .one red1066) red618)),fun _ _ => by code_refl⟩
def entry283 : Entry := ⟨(.bin .q 1 4 (.raw [])),(.mul .one (.sub (.mul .one red1043) red622)),fun _ _ => by code_refl⟩
def red1197 : Term Key := (.mul .one (.mul .one (.atom Dict.k322)))
def entry284 : Entry := ⟨(.bin .v 0 0 (.field .J [1,1])),(.mul .one (.sub (.sub red738 red4) red1197)),fun _ _ => by code_refl⟩
def red1203 : Term Key := (.mul .one (.mul .one (.atom Dict.k320)))
def entry285 : Entry := ⟨(.bin .v 0 0 (.field .J [1])),(.mul .one (.sub (.sub red742 red8) red1203)),fun _ _ => by code_refl⟩
def red1209 : Term Key := (.mul .one (.mul .one (.atom Dict.k321)))
def entry286 : Entry := ⟨(.bin .v 0 0 (.field .J [2])),(.mul .one (.sub (.sub red746 red12) red1209)),fun _ _ => by code_refl⟩
def red1215 : Term Key := (.mul .one (.mul .one (.atom Dict.k319)))
def entry287 : Entry := ⟨(.bin .v 0 0 (.field .J [])),(.mul .one (.sub (.sub red750 red16) red1215)),fun _ _ => by code_refl⟩
def red1221 : Term Key := (.mul .one (.mul .one (.atom Dict.k317)))
def entry288 : Entry := ⟨(.bin .v 0 0 (.field .U [1,1])),(.mul .one (.sub (.sub red754 red20) red1221)),fun _ _ => by code_refl⟩
def red1227 : Term Key := (.mul .one (.mul .one (.atom Dict.k315)))
def entry289 : Entry := ⟨(.bin .v 0 0 (.field .U [1])),(.mul .one (.sub (.sub red758 red24) red1227)),fun _ _ => by code_refl⟩
def red1233 : Term Key := (.mul .one (.mul .one (.atom Dict.k316)))
def entry290 : Entry := ⟨(.bin .v 0 0 (.field .U [2])),(.mul .one (.sub (.sub red762 red28) red1233)),fun _ _ => by code_refl⟩
def red1239 : Term Key := (.mul .one (.mul .one (.atom Dict.k314)))
def entry291 : Entry := ⟨(.bin .v 0 0 (.field .U [])),(.mul .one (.sub (.sub red766 red32) red1239)),fun _ _ => by code_refl⟩
def red1247 : Term Key := (.mul (.arg (.prob .tail .here 3)) red883)
def red1248 : Term Key := (.mul (.arg (.prob .tail .here 3)) red875)
def red1251 : Term Key := (.mul (.arg (.prob .tail .here 2)) red868)
def red1252 : Term Key := (.mul (.arg (.prob .tail .here 2)) red866)
def red1256 : Term Key := (.add red1248 (.add red1251 (.add red1252 (.add red1252 red311))))
def red1271 : Term Key := (.div (.sub (.mul red272 (.arg (.name .N))) (.mul red272 (.arg (.name .m)))) red272)
def red1276 : Term Key := (.mul (.add (.arg (.name .m)) .one) (.sub (.arg (.name .r)) .one))
def red1277 : Term Key := (.sub red1276 (.arg (.rank .prev)))
def red1281 : Term Key := (.div (.sub (.mul red273 (.mul .one (.atom Dict.k310))) (.mul .one (.atom Dict.k313))) red1277)
def red1284 : Term Key := (.div (.sub (.mul red285 (.mul .one (.atom Dict.k307))) (.mul .one (.atom Dict.k311))) red1277)
def red1287 : Term Key := (.div (.sub (.mul red296 (.mul .one (.atom Dict.k279))) (.mul .one (.atom Dict.k312))) red1277)
def red1291 : Term Key := (.add (.div (.sub (.mul red307 (.mul .one (.atom Dict.k268))) (.mul .one (.atom Dict.k297))) red1277) .zero)
def red1307 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k313))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k313))) red1277) (.add red1281 (.add red1281 (.add red1284 (.add red1281 (.add red1284 (.add red1284 (.add red1287 (.add red1281 (.add red1284 (.add red1284 (.add red1287 (.add red1284 (.add red1287 (.add red1287 red1291))))))))))))))))
def entry292 : Entry := ⟨(.bin .v 0 0 (.raw [1,1,1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 4)) red898) (.add (.mul (.arg (.prob .tail .here 3)) red889) (.add red1247 (.add red1248 (.add red1247 (.add (.mul (.arg (.prob .tail .here 2)) red877) (.add red1251 (.add red1248 (.add red1251 (.add red1252 red1256))))))))))) red36) red1307)),fun _ _ => by code_refl⟩
def red1313 : Term Key := (.mul (.arg (.prob .tail .here 2)) red871)
def red1325 : Term Key := (.div (.sub (.mul red273 (.mul .one (.atom Dict.k307))) (.mul .one (.atom Dict.k310))) red1277)
def red1328 : Term Key := (.div (.sub (.mul red285 (.mul .one (.atom Dict.k279))) (.mul .one (.atom Dict.k308))) red1277)
def red1332 : Term Key := (.add (.div (.sub (.mul red296 (.mul .one (.atom Dict.k268))) (.mul .one (.atom Dict.k291))) red1277) .zero)
def red1340 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k310))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k310))) red1277) (.add red1325 (.add red1325 (.add red1328 (.add red1325 (.add red1328 (.add red1328 red1332))))))))
def entry293 : Entry := ⟨(.bin .v 0 0 (.raw [1,1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 3)) red893) (.add (.mul (.arg (.prob .tail .here 2)) red879) (.add red1313 (.add red1313 red300))))) red40) red1340)),fun _ _ => by code_refl⟩
def red1351 : Term Key := (.div (.sub (.mul red273 (.mul .one (.atom Dict.k308))) (.mul .one (.atom Dict.k311))) red1277)
def red1354 : Term Key := (.div (.sub (.mul red285 (.mul .one (.atom Dict.k285))) (.mul .one (.atom Dict.k309))) red1277)
def red1362 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k311))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k311))) red1277) (.add red1284 (.add red1351 (.add red1287 (.add red1351 (.add red1287 (.add red1354 red1291))))))))
def red1365 : Term Key := (.mul .one (.sub (.sub (.mul .one red1256) red44) red1362))
def entry294 : Entry := ⟨(.bin .v 0 0 (.raw [1,1,2])),red1365,fun _ _ => by code_refl⟩
def red1375 : Term Key := (.div (.sub (.mul red273 (.mul .one (.atom Dict.k279))) (.mul .one (.atom Dict.k307))) red1277)
def red1379 : Term Key := (.add (.div (.sub (.mul red285 (.mul .one (.atom Dict.k268))) (.mul .one (.atom Dict.k285))) red1277) .zero)
def red1383 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k307))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k307))) red1277) (.add red1375 (.add red1375 red1379))))
def entry295 : Entry := ⟨(.bin .v 0 0 (.raw [1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 2)) red886) red289)) red48) red1383)),fun _ _ => by code_refl⟩
def red1398 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k308))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k308))) red1277) (.add red1328 (.add (.div (.sub (.mul red273 (.mul .one (.atom Dict.k285))) (.mul .one (.atom Dict.k308))) red1277) red1332))))
def red1401 : Term Key := (.mul .one (.sub (.sub (.mul .one (.add red1313 red300)) red52) red1398))
def entry296 : Entry := ⟨(.bin .v 0 0 (.raw [1,2])),red1401,fun _ _ => by code_refl⟩
def red1411 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k279))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k279))) red1277) (.add (.div (.sub (.mul red273 (.mul .one (.atom Dict.k268))) (.mul .one (.atom Dict.k279))) red1277) .zero)))
def entry297 : Entry := ⟨(.bin .v 0 0 (.raw [1])),(.mul .one (.sub red280 red1411)),fun _ _ => by code_refl⟩
def entry298 : Entry := ⟨(.bin .v 0 0 (.raw [2,1,1])),red1365,fun _ _ => by code_refl⟩
def entry299 : Entry := ⟨(.bin .v 0 0 (.raw [2,1])),red1401,fun _ _ => by code_refl⟩
def red1422 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k309))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k309))) red1277) (.add red1354 (.add red1354 red1291))))
def entry300 : Entry := ⟨(.bin .v 0 0 (.raw [2,2])),(.mul .one (.sub (.sub (.mul .one (.add red1251 red311)) red60) red1422)),fun _ _ => by code_refl⟩
def red1431 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k285))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k285))) red1277) red1379))
def entry301 : Entry := ⟨(.bin .v 0 0 (.raw [2])),(.mul .one (.sub (.sub (.mul .one red289) red64) red1431)),fun _ _ => by code_refl⟩
def red1439 : Term Key := (.mul .one (.add (.div (.sub (.mul red1271 (.mul .one (.atom Dict.k268))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k268))) red1277) .zero))
def entry302 : Entry := ⟨(.bin .v 0 0 (.raw [])),(.mul .one (.sub red263 red1439)),fun _ _ => by code_refl⟩
def red1444 : Term Key := (.mul .one (.mul .one (.atom Dict.k324)))
def entry303 : Entry := ⟨(.bin .v 0 0 (.square .J .J)),(.mul .one (.sub (.sub red770 red81) red1444)),fun _ _ => by code_refl⟩
def red1450 : Term Key := (.mul .one (.mul .one (.atom Dict.k323)))
def red1453 : Term Key := (.mul .one (.sub (.sub red774 red85) red1450))
def entry304 : Entry := ⟨(.bin .v 0 0 (.square .J .U)),red1453,fun _ _ => by code_refl⟩
def entry305 : Entry := ⟨(.bin .v 0 0 (.square .U .J)),red1453,fun _ _ => by code_refl⟩
def red1456 : Term Key := (.mul .one (.mul .one (.atom Dict.k318)))
def entry306 : Entry := ⟨(.bin .v 0 0 (.square .U .U)),(.mul .one (.sub (.sub red778 red89) red1456)),fun _ _ => by code_refl⟩
def red1462 : Term Key := (.mul .one (.mul .one (.atom Dict.k349)))
def entry307 : Entry := ⟨(.bin .v 1 0 (.field .J [1,1])),(.mul .one (.sub (.sub red782 red93) red1462)),fun _ _ => by code_refl⟩
def red1468 : Term Key := (.mul .one (.mul .one (.atom Dict.k347)))
def entry308 : Entry := ⟨(.bin .v 1 0 (.field .J [1])),(.mul .one (.sub (.sub red786 red97) red1468)),fun _ _ => by code_refl⟩
def red1474 : Term Key := (.mul .one (.mul .one (.atom Dict.k348)))
def entry309 : Entry := ⟨(.bin .v 1 0 (.field .J [2])),(.mul .one (.sub (.sub red790 red101) red1474)),fun _ _ => by code_refl⟩
def red1480 : Term Key := (.mul .one (.mul .one (.atom Dict.k346)))
def entry310 : Entry := ⟨(.bin .v 1 0 (.field .J [])),(.mul .one (.sub (.sub red794 red105) red1480)),fun _ _ => by code_refl⟩
def red1486 : Term Key := (.mul .one (.mul .one (.atom Dict.k344)))
def entry311 : Entry := ⟨(.bin .v 1 0 (.field .U [1,1])),(.mul .one (.sub (.sub red798 red109) red1486)),fun _ _ => by code_refl⟩
def red1492 : Term Key := (.mul .one (.mul .one (.atom Dict.k342)))
def entry312 : Entry := ⟨(.bin .v 1 0 (.field .U [1])),(.mul .one (.sub (.sub red802 red113) red1492)),fun _ _ => by code_refl⟩
def red1498 : Term Key := (.mul .one (.mul .one (.atom Dict.k343)))
def entry313 : Entry := ⟨(.bin .v 1 0 (.field .U [2])),(.mul .one (.sub (.sub red806 red117) red1498)),fun _ _ => by code_refl⟩
def red1504 : Term Key := (.mul .one (.mul .one (.atom Dict.k341)))
def entry314 : Entry := ⟨(.bin .v 1 0 (.field .U [])),(.mul .one (.sub (.sub red810 red121) red1504)),fun _ _ => by code_refl⟩
def red1513 : Term Key := (.add (.mul red1041 red320) .zero)
def red1514 : Term Key := (.add (.mul red1039 red329) red1513)
def red1516 : Term Key := (.add (.mul red341 red944) (.add (.mul red1039 red329) red1514))
def red1520 : Term Key := (.add (.mul red331 red936) (.add (.mul red341 red944) (.add (.mul red341 red944) (.add (.mul red1039 red329) red1516))))
def red1533 : Term Key := (.mul red331 (.mul .one (.atom Dict.k310)))
def red1534 : Term Key := (.mul red341 (.mul .one (.atom Dict.k307)))
def red1535 : Term Key := (.mul red1039 (.mul .one (.atom Dict.k279)))
def red1537 : Term Key := (.add (.mul red1041 (.mul .one (.atom Dict.k268))) .zero)
def red1540 : Term Key := (.add red1534 (.add red1535 (.add red1535 red1537)))
def red1544 : Term Key := (.add red1533 (.add red1534 (.add red1534 (.add red1535 red1540))))
def red1554 : Term Key := (.sub .one (.div .one (.arg (.name .r))))
def red1559 : Term Key := (.sub red1276 (.arg (.rank .two)))
def red1564 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k332))) (.mul .one (.atom Dict.k339))) (.mul .one (.atom Dict.k340))) red1559)
def red1568 : Term Key := (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k325))) (.mul .one (.atom Dict.k334))) (.mul .one (.atom Dict.k337))) red1559)
def red1572 : Term Key := (.div (.add (.sub (.mul red296 (.mul .one (.atom Dict.k282))) (.mul .one (.atom Dict.k335))) (.mul .one (.atom Dict.k336))) red1559)
def red1577 : Term Key := (.add (.div (.add (.sub (.mul red307 red484) (.mul .one (.atom Dict.k300))) (.mul .one (.atom Dict.k301))) red1559) .zero)
def red1592 : Term Key := (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k339))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k339))) (.mul .one (.atom Dict.k339))) red1559) (.add red1564 (.add red1564 (.add red1568 (.add red1564 (.add red1568 (.add red1568 (.add red1572 (.add red1564 (.add red1568 (.add red1568 (.add red1572 (.add red1568 (.add red1572 (.add red1572 red1577)))))))))))))))
def red1595 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k313))) (.add red1533 (.add red1533 (.add red1534 (.add red1533 (.add red1534 (.add red1534 (.add red1535 red1544))))))))) (.mul red1554 red1592)))
def entry315 : Entry := ⟨(.bin .v 1 0 (.raw [1,1,1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red924) (.add (.mul red331 red936) (.add (.mul red331 red936) (.add (.mul red341 red944) (.add (.mul red331 red936) (.add (.mul red341 red944) (.add (.mul red341 red944) (.add (.mul red1039 red329) red1520))))))))) red131) red1595)),fun _ _ => by code_refl⟩
def red1603 : Term Key := (.add (.mul red1039 red320) .zero)
def red1604 : Term Key := (.add (.mul red341 red329) red1603)
def red1606 : Term Key := (.add (.mul red331 red944) (.add (.mul red341 red329) red1604))
def red1614 : Term Key := (.mul red331 (.mul .one (.atom Dict.k307)))
def red1615 : Term Key := (.mul red341 (.mul .one (.atom Dict.k279)))
def red1617 : Term Key := (.add (.mul red1039 (.mul .one (.atom Dict.k268))) .zero)
def red1620 : Term Key := (.add red1614 (.add red1615 (.add red1615 red1617)))
def red1633 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k325))) (.mul .one (.atom Dict.k332))) (.mul .one (.atom Dict.k333))) red1559)
def red1637 : Term Key := (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k282))) (.mul .one (.atom Dict.k327))) (.mul .one (.atom Dict.k328))) red1559)
def red1642 : Term Key := (.add (.div (.add (.sub (.mul red296 red484) (.mul .one (.atom Dict.k294))) (.mul .one (.atom Dict.k295))) red1559) .zero)
def red1651 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k310))) (.add red1614 (.add red1614 (.add red1615 red1620))))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k332))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k332))) (.mul .one (.atom Dict.k332))) red1559) (.add red1633 (.add red1633 (.add red1637 (.add red1633 (.add red1637 (.add red1637 red1642)))))))))
def entry316 : Entry := ⟨(.bin .v 1 0 (.raw [1,1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red936) (.add (.mul red331 red944) (.add (.mul red331 red944) (.add (.mul red341 red329) red1606))))) red135) (.mul .one red1651))),fun _ _ => by code_refl⟩
def red1659 : Term Key := (.add (.mul red341 red339) red1513)
def red1661 : Term Key := (.add (.mul red331 red933) (.add (.mul red1039 red329) red1659))
def red1669 : Term Key := (.mul red331 (.mul .one (.atom Dict.k308)))
def red1670 : Term Key := (.mul red341 (.mul .one (.atom Dict.k285)))
def red1673 : Term Key := (.add red1669 (.add red1535 (.add red1670 red1537)))
def red1686 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k327))) (.mul .one (.atom Dict.k334))) (.mul .one (.atom Dict.k338))) red1559)
def red1690 : Term Key := (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k288))) (.mul .one (.atom Dict.k330))) (.mul .one (.atom Dict.k331))) red1559)
def red1699 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k311))) (.add red1534 (.add red1669 (.add red1535 red1673))))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k334))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k334))) (.mul .one (.atom Dict.k334))) red1559) (.add red1568 (.add red1686 (.add red1572 (.add red1686 (.add red1572 (.add red1690 red1577)))))))))
def red1703 : Term Key := (.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red914) (.add (.mul red341 red944) (.add (.mul red331 red933) (.add (.mul red1039 red329) red1661))))) red139) (.mul .one red1699)))
def entry317 : Entry := ⟨(.bin .v 1 0 (.raw [1,1,2])),red1703,fun _ _ => by code_refl⟩
def red1706 : Term Key := (.add (.mul red331 red329) red343)
def red1712 : Term Key := (.mul red331 (.mul .one (.atom Dict.k279)))
def red1714 : Term Key := (.add (.mul red341 (.mul .one (.atom Dict.k268))) .zero)
def red1726 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k282))) (.mul .one (.atom Dict.k325))) (.mul .one (.atom Dict.k326))) red1559)
def red1731 : Term Key := (.add (.div (.add (.sub (.mul red285 red484) (.mul .one (.atom Dict.k288))) (.mul .one (.atom Dict.k289))) red1559) .zero)
def red1737 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k307))) (.add red1712 (.add red1712 red1714)))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k325))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k325))) (.mul .one (.atom Dict.k325))) red1559) (.add red1726 (.add red1726 red1731))))))
def entry318 : Entry := ⟨(.bin .v 1 0 (.raw [1,1])),(.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red944) (.add (.mul red331 red329) red1706))) red143) red1737)),fun _ _ => by code_refl⟩
def red1743 : Term Key := (.add (.mul red331 red339) red1603)
def red1750 : Term Key := (.add (.mul red331 (.mul .one (.atom Dict.k285))) red1617)

#print axioms red1750
end Erdos1020.Slice.Traces.Moments.Code
