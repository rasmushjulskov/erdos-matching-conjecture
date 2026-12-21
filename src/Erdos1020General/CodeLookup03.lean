import Erdos1020General.CodeLookup02

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red1766 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k308))) (.add red1615 red1750))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k327))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k327))) (.mul .one (.atom Dict.k327))) red1559) (.add red1637 (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k288))) (.mul .one (.atom Dict.k327))) (.mul .one (.atom Dict.k329))) red1559) red1642)))))
def red1770 : Term Key := (.mul .one (.sub (.sub (.mul .one (.add (.mul red321 red933) (.add (.mul red341 red329) red1743))) red147) (.mul .one red1766)))
def entry319 : Entry := ⟨(.bin .v 1 0 (.raw [1,2])),red1770,fun _ _ => by code_refl⟩
def red1774 : Term Key := (.add (.mul red331 (.mul .one (.atom Dict.k268))) .zero)
def red1788 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k279))) red1774)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k282))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k282))) (.mul .one (.atom Dict.k282))) red1559) (.add (.div (.add (.sub (.mul red273 red484) (.mul .one (.atom Dict.k282))) (.mul .one (.atom Dict.k283))) red1559) .zero))))
def entry320 : Entry := ⟨(.bin .v 1 0 (.raw [1])),(.mul .one (.sub red336 (.mul .one red1788))),fun _ _ => by code_refl⟩
def entry321 : Entry := ⟨(.bin .v 1 0 (.raw [2,1,1])),red1703,fun _ _ => by code_refl⟩
def entry322 : Entry := ⟨(.bin .v 1 0 (.raw [2,1])),red1770,fun _ _ => by code_refl⟩
def red1809 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k309))) (.add red1670 (.add red1670 red1537)))) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k330))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k330))) (.mul .one (.atom Dict.k330))) red1559) (.add red1690 (.add red1690 red1577))))))
def entry323 : Entry := ⟨(.bin .v 1 0 (.raw [2,2])),(.mul .one (.sub (.sub (.mul .one (.add (.mul red321 (.add red907 red910)) (.add (.mul red341 red339) red1659))) red155) red1809)),fun _ _ => by code_refl⟩
def red1824 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k285))) red1714)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k288))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k288))) (.mul .one (.atom Dict.k288))) red1559) red1731))))
def entry324 : Entry := ⟨(.bin .v 1 0 (.raw [2])),(.mul .one (.sub red346 red1824)),fun _ _ => by code_refl⟩
def red1838 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add (.mul red321 (.mul .one (.atom Dict.k268))) .zero)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 red484) (.mul (.mul (.arg (.rank .prev)) .one) (.sub .one (.atom Dict.k270)))) red484) red1559) .zero))))
def entry325 : Entry := ⟨(.bin .v 1 0 (.raw [])),(.mul .one (.sub red325 red1838)),fun _ _ => by code_refl⟩
def red1843 : Term Key := (.mul .one (.mul .one (.atom Dict.k351)))
def entry326 : Entry := ⟨(.bin .v 1 0 (.square .J .J)),(.mul .one (.sub (.sub red814 red172) red1843)),fun _ _ => by code_refl⟩
def red1849 : Term Key := (.mul .one (.mul .one (.atom Dict.k350)))
def red1852 : Term Key := (.mul .one (.sub (.sub red818 red176) red1849))
def entry327 : Entry := ⟨(.bin .v 1 0 (.square .J .U)),red1852,fun _ _ => by code_refl⟩
def entry328 : Entry := ⟨(.bin .v 1 0 (.square .U .J)),red1852,fun _ _ => by code_refl⟩
def red1855 : Term Key := (.mul .one (.mul .one (.atom Dict.k345)))
def entry329 : Entry := ⟨(.bin .v 1 0 (.square .U .U)),(.mul .one (.sub (.sub red822 red180) red1855)),fun _ _ => by code_refl⟩
def red1861 : Term Key := (.mul .one (.mul .one (.atom Dict.k358)))
def entry330 : Entry := ⟨(.bin .v 1 1 (.field .J [1])),(.mul .one (.sub (.sub red826 red184) red1861)),fun _ _ => by code_refl⟩
def red1867 : Term Key := (.mul .one (.mul .one (.atom Dict.k353)))
def entry331 : Entry := ⟨(.bin .v 1 1 (.field .J [])),(.mul .one (.sub (.sub red830 red188) red1867)),fun _ _ => by code_refl⟩
def red1873 : Term Key := (.mul .one (.mul .one (.atom Dict.k357)))
def entry332 : Entry := ⟨(.bin .v 1 1 (.field .U [1])),(.mul .one (.sub (.sub red834 red192) red1873)),fun _ _ => by code_refl⟩
def red1879 : Term Key := (.mul .one (.mul .one (.atom Dict.k352)))
def entry333 : Entry := ⟨(.bin .v 1 1 (.field .U [])),(.mul .one (.sub (.sub red838 red196) red1879)),fun _ _ => by code_refl⟩
def red1893 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k333))) (.mul .one (.atom Dict.k340))) (.mul .one (.atom Dict.k337))) red1559)
def red1897 : Term Key := (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k326))) (.mul .one (.atom Dict.k338))) (.mul .one (.atom Dict.k336))) red1559)
def red1902 : Term Key := (.add (.div (.add (.sub (.mul red296 (.mul .one (.atom Dict.k283))) (.mul .one (.atom Dict.k356))) (.mul .one (.atom Dict.k301))) red1559) .zero)
def red1912 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1544) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k340))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k340))) (.mul .one (.atom Dict.k340))) red1559) (.add red1893 (.add red1893 (.add red1897 (.add red1893 (.add red1897 (.add red1897 red1902))))))))))
def entry334 : Entry := ⟨(.bin .v 1 1 (.raw [1,1,1])),(.mul .one (.sub (.sub (.mul .one red1520) red200) red1912)),fun _ _ => by code_refl⟩
def red1926 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k326))) (.mul .one (.atom Dict.k333))) (.mul .one (.atom Dict.k328))) red1559)
def red1931 : Term Key := (.add (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k283))) (.mul .one (.atom Dict.k329))) (.mul .one (.atom Dict.k295))) red1559) .zero)
def red1937 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1620) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k333))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k333))) (.mul .one (.atom Dict.k333))) red1559) (.add red1926 (.add red1926 red1931))))))
def entry335 : Entry := ⟨(.bin .v 1 1 (.raw [1,1])),(.mul .one (.sub (.sub (.mul .one red1606) red204) red1937)),fun _ _ => by code_refl⟩
def red1956 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) red1673) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k338))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k338))) (.mul .one (.atom Dict.k338))) red1559) (.add red1897 (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k329))) (.mul .one (.atom Dict.k338))) (.mul .one (.atom Dict.k331))) red1559) red1902)))))
def red1960 : Term Key := (.mul .one (.sub (.sub (.mul .one red1661) red208) (.mul .one red1956)))
def entry336 : Entry := ⟨(.bin .v 1 1 (.raw [1,2])),red1960,fun _ _ => by code_refl⟩
def red1975 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add red1712 red1714)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k326))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k326))) (.mul .one (.atom Dict.k326))) red1559) (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k283))) (.mul .one (.atom Dict.k326))) (.mul .one (.atom Dict.k289))) red1559) .zero))))
def entry337 : Entry := ⟨(.bin .v 1 1 (.raw [1])),(.mul .one (.sub (.sub (.mul .one red1706) red212) (.mul .one red1975))),fun _ _ => by code_refl⟩
def entry338 : Entry := ⟨(.bin .v 1 1 (.raw [2,1])),red1960,fun _ _ => by code_refl⟩
def red1990 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1750) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k329))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k329))) (.mul .one (.atom Dict.k329))) red1559) red1931))))
def entry339 : Entry := ⟨(.bin .v 1 1 (.raw [2])),(.mul .one (.sub (.sub (.mul .one red1743) red216) red1990)),fun _ _ => by code_refl⟩
def red2003 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1774) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k283))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k283))) (.mul .one (.atom Dict.k283))) red1559) .zero))))
def entry340 : Entry := ⟨(.bin .v 1 1 (.raw [])),(.mul .one (.sub (.sub (.mul .one red333) red220) red2003)),fun _ _ => by code_refl⟩
def red2008 : Term Key := (.mul .one (.mul .one (.atom Dict.k355)))
def entry341 : Entry := ⟨(.bin .v 1 2 (.field .J [])),(.mul .one (.sub (.sub red842 red224) red2008)),fun _ _ => by code_refl⟩
def red2014 : Term Key := (.mul .one (.mul .one (.atom Dict.k354)))
def entry342 : Entry := ⟨(.bin .v 1 2 (.field .U [])),(.mul .one (.sub (.sub red846 red228) red2014)),fun _ _ => by code_refl⟩
def red2028 : Term Key := (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k328))) (.mul .one (.atom Dict.k337))) (.mul .one (.atom Dict.k336))) red1559)
def red2033 : Term Key := (.add (.div (.add (.sub (.mul red285 (.mul .one (.atom Dict.k289))) (.mul .one (.atom Dict.k331))) (.mul .one (.atom Dict.k301))) red1559) .zero)
def red2039 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1540) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k337))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k337))) (.mul .one (.atom Dict.k337))) red1559) (.add red2028 (.add red2028 red2033))))))
def entry343 : Entry := ⟨(.bin .v 1 2 (.raw [1,1])),(.mul .one (.sub (.sub (.mul .one red1516) red232) red2039)),fun _ _ => by code_refl⟩
def red2057 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add red1615 red1617)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k328))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k328))) (.mul .one (.atom Dict.k328))) red1559) (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k289))) (.mul .one (.atom Dict.k328))) (.mul .one (.atom Dict.k295))) red1559) .zero))))
def entry344 : Entry := ⟨(.bin .v 1 2 (.raw [1])),(.mul .one (.sub (.sub (.mul .one red1604) red236) (.mul .one red2057))),fun _ _ => by code_refl⟩
def red2072 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.add red1670 red1537)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k331))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k331))) (.mul .one (.atom Dict.k331))) red1559) red2033))))
def entry345 : Entry := ⟨(.bin .v 1 2 (.raw [2])),(.mul .one (.sub (.sub (.mul .one red1659) red240) red2072)),fun _ _ => by code_refl⟩
def red2085 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1714) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k289))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k289))) (.mul .one (.atom Dict.k289))) red1559) .zero))))
def entry346 : Entry := ⟨(.bin .v 1 2 (.raw [])),(.mul .one (.sub (.sub (.mul .one red343) red244) red2085)),fun _ _ => by code_refl⟩
def red2102 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.add red1535 red1537)) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k336))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k336))) (.mul .one (.atom Dict.k336))) red1559) (.add (.div (.add (.sub (.mul red273 (.mul .one (.atom Dict.k295))) (.mul .one (.atom Dict.k336))) (.mul .one (.atom Dict.k301))) red1559) .zero))))
def entry347 : Entry := ⟨(.bin .v 1 3 (.raw [1])),(.mul .one (.sub (.sub (.mul .one red1514) red248) (.mul .one red2102))),fun _ _ => by code_refl⟩
def red2117 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1617) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k295))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k295))) (.mul .one (.atom Dict.k295))) red1559) .zero))))
def entry348 : Entry := ⟨(.bin .v 1 3 (.raw [])),(.mul .one (.sub (.sub (.mul .one red1603) red252) red2117)),fun _ _ => by code_refl⟩
def red2131 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) red1537) (.mul red1554 (.add (.div (.add (.sub (.mul red1271 (.mul .one (.atom Dict.k301))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k301))) (.mul .one (.atom Dict.k301))) red1559) .zero))))
def entry349 : Entry := ⟨(.bin .v 1 4 (.raw [])),(.mul .one (.sub (.sub (.mul .one red1513) red256) red2131)),fun _ _ => by code_refl⟩
def entry350 : Entry := ⟨Dict.k322,(.mul .one red1197),fun _ _ => by code_refl⟩
def entry351 : Entry := ⟨Dict.k320,(.mul .one red1203),fun _ _ => by code_refl⟩
def entry352 : Entry := ⟨Dict.k321,(.mul .one red1209),fun _ _ => by code_refl⟩
def entry353 : Entry := ⟨Dict.k319,(.mul .one red1215),fun _ _ => by code_refl⟩
def entry354 : Entry := ⟨Dict.k317,(.mul .one red1221),fun _ _ => by code_refl⟩
def entry355 : Entry := ⟨Dict.k315,(.mul .one red1227),fun _ _ => by code_refl⟩
def entry356 : Entry := ⟨Dict.k316,(.mul .one red1233),fun _ _ => by code_refl⟩
def entry357 : Entry := ⟨Dict.k314,(.mul .one red1239),fun _ _ => by code_refl⟩
def entry358 : Entry := ⟨(.bin .w 0 0 (.raw [1,1,1,1])),(.mul .one red1307),fun _ _ => by code_refl⟩
def entry359 : Entry := ⟨(.bin .w 0 0 (.raw [1,1,1])),(.mul .one red1340),fun _ _ => by code_refl⟩
def entry360 : Entry := ⟨(.bin .w 0 0 (.raw [1,1,2])),(.mul .one red1362),fun _ _ => by code_refl⟩
def entry361 : Entry := ⟨(.bin .w 0 0 (.raw [1,1])),(.mul .one red1383),fun _ _ => by code_refl⟩
def entry362 : Entry := ⟨(.bin .w 0 0 (.raw [1,2])),(.mul .one red1398),fun _ _ => by code_refl⟩
def entry363 : Entry := ⟨(.bin .w 0 0 (.raw [1])),(.mul .one red1411),fun _ _ => by code_refl⟩
def entry364 : Entry := ⟨(.bin .w 0 0 (.raw [2,1,1])),(.mul .one red1362),fun _ _ => by code_refl⟩
def entry365 : Entry := ⟨(.bin .w 0 0 (.raw [2,1])),(.mul .one red1398),fun _ _ => by code_refl⟩
def entry366 : Entry := ⟨(.bin .w 0 0 (.raw [2,2])),(.mul .one red1422),fun _ _ => by code_refl⟩
def entry367 : Entry := ⟨(.bin .w 0 0 (.raw [2])),(.mul .one red1431),fun _ _ => by code_refl⟩
def entry368 : Entry := ⟨(.bin .w 0 0 (.raw [])),(.mul .one red1439),fun _ _ => by code_refl⟩
def entry369 : Entry := ⟨Dict.k324,(.mul .one red1444),fun _ _ => by code_refl⟩
def entry370 : Entry := ⟨Dict.k323,(.mul .one red1450),fun _ _ => by code_refl⟩
def entry371 : Entry := ⟨(.bin .w 0 0 (.square .U .J)),(.mul .one red1450),fun _ _ => by code_refl⟩
def entry372 : Entry := ⟨Dict.k318,(.mul .one red1456),fun _ _ => by code_refl⟩
def entry373 : Entry := ⟨Dict.k349,(.mul .one red1462),fun _ _ => by code_refl⟩
def entry374 : Entry := ⟨Dict.k347,(.mul .one red1468),fun _ _ => by code_refl⟩
def entry375 : Entry := ⟨Dict.k348,(.mul .one red1474),fun _ _ => by code_refl⟩
def entry376 : Entry := ⟨Dict.k346,(.mul .one red1480),fun _ _ => by code_refl⟩
def entry377 : Entry := ⟨Dict.k344,(.mul .one red1486),fun _ _ => by code_refl⟩
def entry378 : Entry := ⟨Dict.k342,(.mul .one red1492),fun _ _ => by code_refl⟩
def entry379 : Entry := ⟨Dict.k343,(.mul .one red1498),fun _ _ => by code_refl⟩
def entry380 : Entry := ⟨Dict.k341,(.mul .one red1504),fun _ _ => by code_refl⟩
def entry381 : Entry := ⟨(.bin .w 1 0 (.raw [1,1,1,1])),(.mul .one red1595),fun _ _ => by code_refl⟩
def entry382 : Entry := ⟨(.bin .w 1 0 (.raw [1,1,1])),(.mul .one (.mul .one red1651)),fun _ _ => by code_refl⟩
def entry383 : Entry := ⟨(.bin .w 1 0 (.raw [1,1,2])),(.mul .one (.mul .one red1699)),fun _ _ => by code_refl⟩
def entry384 : Entry := ⟨(.bin .w 1 0 (.raw [1,1])),(.mul .one red1737),fun _ _ => by code_refl⟩
def entry385 : Entry := ⟨(.bin .w 1 0 (.raw [1,2])),(.mul .one (.mul .one red1766)),fun _ _ => by code_refl⟩
def entry386 : Entry := ⟨(.bin .w 1 0 (.raw [1])),(.mul .one (.mul .one red1788)),fun _ _ => by code_refl⟩
def entry387 : Entry := ⟨(.bin .w 1 0 (.raw [2,1,1])),(.mul .one (.mul .one red1699)),fun _ _ => by code_refl⟩
def entry388 : Entry := ⟨(.bin .w 1 0 (.raw [2,1])),(.mul .one (.mul .one red1766)),fun _ _ => by code_refl⟩
def entry389 : Entry := ⟨(.bin .w 1 0 (.raw [2,2])),(.mul .one red1809),fun _ _ => by code_refl⟩
def entry390 : Entry := ⟨(.bin .w 1 0 (.raw [2])),(.mul .one red1824),fun _ _ => by code_refl⟩
def entry391 : Entry := ⟨(.bin .w 1 0 (.raw [])),(.mul .one red1838),fun _ _ => by code_refl⟩
def entry392 : Entry := ⟨Dict.k351,(.mul .one red1843),fun _ _ => by code_refl⟩
def entry393 : Entry := ⟨Dict.k350,(.mul .one red1849),fun _ _ => by code_refl⟩
def entry394 : Entry := ⟨(.bin .w 1 0 (.square .U .J)),(.mul .one red1849),fun _ _ => by code_refl⟩
def entry395 : Entry := ⟨Dict.k345,(.mul .one red1855),fun _ _ => by code_refl⟩
def entry396 : Entry := ⟨Dict.k358,(.mul .one red1861),fun _ _ => by code_refl⟩
def entry397 : Entry := ⟨Dict.k353,(.mul .one red1867),fun _ _ => by code_refl⟩
def entry398 : Entry := ⟨Dict.k357,(.mul .one red1873),fun _ _ => by code_refl⟩
def entry399 : Entry := ⟨Dict.k352,(.mul .one red1879),fun _ _ => by code_refl⟩
def entry400 : Entry := ⟨(.bin .w 1 1 (.raw [1,1,1])),(.mul .one red1912),fun _ _ => by code_refl⟩
def entry401 : Entry := ⟨(.bin .w 1 1 (.raw [1,1])),(.mul .one red1937),fun _ _ => by code_refl⟩
def entry402 : Entry := ⟨(.bin .w 1 1 (.raw [1,2])),(.mul .one (.mul .one red1956)),fun _ _ => by code_refl⟩
def entry403 : Entry := ⟨(.bin .w 1 1 (.raw [1])),(.mul .one (.mul .one red1975)),fun _ _ => by code_refl⟩
def entry404 : Entry := ⟨(.bin .w 1 1 (.raw [2,1])),(.mul .one (.mul .one red1956)),fun _ _ => by code_refl⟩
def entry405 : Entry := ⟨(.bin .w 1 1 (.raw [2])),(.mul .one red1990),fun _ _ => by code_refl⟩
def entry406 : Entry := ⟨(.bin .w 1 1 (.raw [])),(.mul .one red2003),fun _ _ => by code_refl⟩
def entry407 : Entry := ⟨Dict.k355,(.mul .one red2008),fun _ _ => by code_refl⟩
def entry408 : Entry := ⟨Dict.k354,(.mul .one red2014),fun _ _ => by code_refl⟩
def entry409 : Entry := ⟨(.bin .w 1 2 (.raw [1,1])),(.mul .one red2039),fun _ _ => by code_refl⟩
def entry410 : Entry := ⟨(.bin .w 1 2 (.raw [1])),(.mul .one (.mul .one red2057)),fun _ _ => by code_refl⟩
def entry411 : Entry := ⟨(.bin .w 1 2 (.raw [2])),(.mul .one red2072),fun _ _ => by code_refl⟩
def entry412 : Entry := ⟨(.bin .w 1 2 (.raw [])),(.mul .one red2085),fun _ _ => by code_refl⟩
def entry413 : Entry := ⟨(.bin .w 1 3 (.raw [1])),(.mul .one (.mul .one red2102)),fun _ _ => by code_refl⟩
def entry414 : Entry := ⟨(.bin .w 1 3 (.raw [])),(.mul .one red2117),fun _ _ => by code_refl⟩
def entry415 : Entry := ⟨(.bin .w 1 4 (.raw [])),(.mul .one red2131),fun _ _ => by code_refl⟩
def entry416 : Entry := ⟨Dict.k0,(.atom Dict.k0),fun _ _ => by code_refl⟩
def red2200 : Term Key := (.sub (.mul (.div .zero red272) .one) .zero)
def red2197 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) .one) .zero)
def red2203 : Term Key := (.sub (.mul (.div .zero red272) red2200) (.add red2197 .zero))
def red2208 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2197) .zero)
def red2209 : Term Key := (.add (.mul (.arg (.prob .all .here 2)) red2203) red2208)
def red2212 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2200) .zero)
def entry417 : Entry := ⟨(.first 0 0),(.sub (.mul .one red2209) (.mul (.mul .one red2212) (.mul .one red2212))),fun _ _ => by code_refl⟩
def red2218 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) .one) .zero)
def red2221 : Term Key := (.sub (.mul (.div .zero red272) red2197) (.add red2218 .zero))
def red2222 : Term Key := (.mul (.arg (.prob .all .here 2)) red2221)
def red2224 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2218) .zero)
def red2226 : Term Key := (.mul .one (.add red2222 red2224))
def entry418 : Entry := ⟨(.first 1 0),(.sub red2226 (.mul (.mul .one red2208) (.mul .one red2212))),fun _ _ => by code_refl⟩
def red2232 : Term Key := (.sub (.mul (.div (.atom Dict.k17) red272) .one) .zero)
def red2235 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2197) (.add red2232 .zero))
def red2236 : Term Key := (.mul (.arg (.prob .all .here 2)) red2235)
def red2238 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2232) .zero)
def red2240 : Term Key := (.mul .one (.add red2236 red2238))
def entry419 : Entry := ⟨(.first 1 1),(.sub red2240 (.mul (.mul .one red2208) (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2250 : Term Key := (.div (.mul red272 (.arg (.name .N))) red272)
def red2248 : Term Key := (.mul .one (.mul .one (.atom Dict.k23)))
def red2254 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2248) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k23)))) (.arg (.name .m))))
def red2245 : Term Key := (.mul .one (.mul .one (.atom Dict.k20)))
def red2262 : Term Key := (.sub (.add red2254 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) red2245) red2248) (.arg (.name .m)))) .zero)) (.mul red2245 (.mul .one red2212)))
def entry420 : Entry := ⟨(.first 10 0),red2262,fun _ _ => by code_refl⟩
def red2265 : Term Key := (.mul .one (.mul .one (.atom Dict.k34)))
def entry421 : Entry := ⟨(.first 10 1),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2265) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k34)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) red2245) red2265) (.arg (.name .m)))) .zero)) (.mul red2245 (.mul .one red2208))),fun _ _ => by code_refl⟩
def entry422 : Entry := ⟨Dict.k72,(.atom Dict.k72),fun _ _ => by code_refl⟩
def red2282 : Term Key := (.mul .one (.mul .one (.atom Dict.k36)))
def entry423 : Entry := ⟨(.first 10 2),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2282) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k36)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) red2245) red2282) (.arg (.name .m)))) .zero)) (.mul red2245 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry424 : Entry := ⟨(.first 10 3),(.mul (.arg (.name .b)) red2262),fun _ _ => by code_refl⟩
def entry425 : Entry := ⟨Dict.k66,(.atom Dict.k66),fun _ _ => by code_refl⟩
def entry426 : Entry := ⟨Dict.k67,(.atom Dict.k67),fun _ _ => by code_refl⟩
def entry427 : Entry := ⟨Dict.k68,(.atom Dict.k68),fun _ _ => by code_refl⟩
def entry428 : Entry := ⟨Dict.k69,(.atom Dict.k69),fun _ _ => by code_refl⟩
def entry429 : Entry := ⟨Dict.k70,(.atom Dict.k70),fun _ _ => by code_refl⟩
def entry430 : Entry := ⟨Dict.k71,(.atom Dict.k71),fun _ _ => by code_refl⟩
def red2307 : Term Key := (.mul .one (.mul .one (.atom Dict.k41)))
def red2328 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k25))) (.arg (.name .m))))
def red2332 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k23))) (.arg (.name .m))))
def red2310 : Term Key := (.mul (.sub .one (.arg (.name .b))) (.sub .one (.atom Dict.k0)))
def red2337 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k21))) (.arg (.name .m)))) .zero)
def red2344 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k25))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k25))) (.arg (.name .m)))) (.add red2328 (.add red2328 (.add red2332 (.add red2328 (.add red2332 (.add red2332 red2337)))))))
def red2353 : Term Key := (.mul .one (.mul .one (.atom Dict.k29)))
def red2362 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k22))) (.arg (.name .m))))
def red2367 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k20))) (.arg (.name .m)))) .zero)
def red2370 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k22))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k22))) (.arg (.name .m)))) (.add red2362 (.add red2362 red2367)))
def red2374 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2353) (.mul (.arg (.name .B)) (.mul .one red2370)))
def red2376 : Term Key := (.sub (.add (.mul (.sub .one (.arg (.name .B))) red2307) (.mul (.arg (.name .B)) (.mul .one red2344))) (.mul red2374 (.mul .one red2212)))
def entry431 : Entry := ⟨(.first 11 0),red2376,fun _ _ => by code_refl⟩
def red2379 : Term Key := (.mul .one (.mul .one (.atom Dict.k42)))
def red2390 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k26))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k26))) (.arg (.name .m))))
def red2394 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k26))) (.arg (.name .m))))
def red2398 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k23))) (.mul .one (.atom Dict.k26))) (.arg (.name .m))))
def red2402 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k24))) (.arg (.name .m))))
def red2406 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k34))) (.arg (.name .m))))
def red2411 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k32))) (.arg (.name .m)))) .zero)
def red2418 : Term Key := (.add red2390 (.add red2394 (.add red2398 (.add red2402 (.add red2398 (.add red2402 (.add red2406 red2411)))))))
def entry432 : Entry := ⟨(.first 11 1),(.sub (.add (.mul (.sub .one (.arg (.name .B))) red2379) (.mul (.arg (.name .B)) (.mul .one red2418))) (.mul red2374 (.mul .one red2208))),fun _ _ => by code_refl⟩
def entry433 : Entry := ⟨Dict.k79,(.atom Dict.k79),fun _ _ => by code_refl⟩
def entry434 : Entry := ⟨Dict.k80,(.atom Dict.k80),fun _ _ => by code_refl⟩
def red2429 : Term Key := (.mul .one (.mul .one (.atom Dict.k43)))
def red2445 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k27))) (.arg (.name .m))))
def red2449 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k24))) (.mul .one (.atom Dict.k27))) (.arg (.name .m))))
def red2453 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k44))) (.arg (.name .m))))
def red2463 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k37))) (.arg (.name .m)))) .zero)
def red2464 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k21))) (.mul .one (.atom Dict.k36))) (.arg (.name .m)))) red2463)
def red2471 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k27))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k27))) (.arg (.name .m)))) (.add red2445 (.add red2449 (.add red2453 (.add red2449 (.add red2453 red2464)))))))
def entry435 : Entry := ⟨(.first 11 2),(.sub (.add (.mul (.sub .one (.arg (.name .B))) red2429) (.mul (.arg (.name .B)) red2471)) (.mul red2374 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry436 : Entry := ⟨(.first 11 3),(.mul (.arg (.name .b)) red2376),fun _ _ => by code_refl⟩
def entry437 : Entry := ⟨Dict.k73,(.atom Dict.k73),fun _ _ => by code_refl⟩
def entry438 : Entry := ⟨Dict.k74,(.atom Dict.k74),fun _ _ => by code_refl⟩
def entry439 : Entry := ⟨Dict.k75,(.atom Dict.k75),fun _ _ => by code_refl⟩
def entry440 : Entry := ⟨Dict.k76,(.atom Dict.k76),fun _ _ => by code_refl⟩
def entry441 : Entry := ⟨Dict.k77,(.atom Dict.k77),fun _ _ => by code_refl⟩
def entry442 : Entry := ⟨Dict.k78,(.atom Dict.k78),fun _ _ => by code_refl⟩
def red2485 : Term Key := (.sub (.mul (.div .zero red272) red2218) (.add red2232 .zero))
def red2486 : Term Key := (.mul (.arg (.prob .all .here 2)) red2485)
def red2488 : Term Key := (.mul .one (.add red2486 red2238))
def entry443 : Entry := ⟨(.first 2 0),(.sub red2488 (.mul (.mul .one red2224) (.mul .one red2212))),fun _ _ => by code_refl⟩
def red2492 : Term Key := (.sub (.mul (.div (.atom Dict.k18) red272) .one) .zero)
def red2495 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2218) (.add red2492 .zero))
def red2496 : Term Key := (.mul (.arg (.prob .all .here 2)) red2495)
def red2498 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2492) .zero)
def red2500 : Term Key := (.mul .one (.add red2496 red2498))
def entry444 : Entry := ⟨(.first 2 1),(.sub red2500 (.mul (.mul .one red2224) (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2506 : Term Key := (.sub (.mul (.div (.atom Dict.k19) red272) .one) .zero)
def red2509 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2218) (.add red2506 .zero))
def red2510 : Term Key := (.mul (.arg (.prob .all .here 2)) red2509)

#print axioms red2510
end Erdos1020.Slice.Traces.Moments.Code
