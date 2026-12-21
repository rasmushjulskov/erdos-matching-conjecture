import Erdos1020General.CodeLookup15

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def entry1310 : Entry := ⟨(.move 4 4),red11134,fun _ _ => by code_refl⟩
def entry1311 : Entry := ⟨(.move 5 3),(.mul (.arg (.name .b)) (.sub red11162 (.mul red3404 red2562))),fun _ _ => by code_refl⟩
def entry1312 : Entry := ⟨(.move 5 4),red11116,fun _ _ => by code_refl⟩
def entry1313 : Entry := ⟨Dict.k83,(.atom Dict.k83),fun _ _ => by code_refl⟩
def entry1314 : Entry := ⟨(.move 6 3),(.mul (.arg (.name .b)) (.sub red11150 (.mul red3404 red2605))),fun _ _ => by code_refl⟩
def entry1315 : Entry := ⟨(.move 6 4),red11104,fun _ _ => by code_refl⟩
def entry1316 : Entry := ⟨Dict.k86,(.atom Dict.k86),fun _ _ => by code_refl⟩
def entry1317 : Entry := ⟨Dict.k87,(.atom Dict.k87),fun _ _ => by code_refl⟩
def entry1318 : Entry := ⟨(.move 7 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3696) (.mul (.arg (.name .B)) red17909)) (.mul red3404 red2543))),fun _ _ => by code_refl⟩
def entry1319 : Entry := ⟨(.move 7 4),red17808,fun _ _ => by code_refl⟩
def entry1320 : Entry := ⟨Dict.k92,(.atom Dict.k92),fun _ _ => by code_refl⟩
def entry1321 : Entry := ⟨Dict.k93,(.atom Dict.k93),fun _ _ => by code_refl⟩
def entry1322 : Entry := ⟨Dict.k94,(.atom Dict.k94),fun _ _ => by code_refl⟩
def entry1323 : Entry := ⟨(.move 8 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3721) (.mul (.arg (.name .B)) red17919)) (.mul red3404 red2755))),fun _ _ => by code_refl⟩
def entry1324 : Entry := ⟨(.move 8 4),red17815,fun _ _ => by code_refl⟩
def entry1325 : Entry := ⟨Dict.k99,(.atom Dict.k99),fun _ _ => by code_refl⟩
def entry1326 : Entry := ⟨Dict.k100,(.atom Dict.k100),fun _ _ => by code_refl⟩
def entry1327 : Entry := ⟨Dict.k101,(.atom Dict.k101),fun _ _ => by code_refl⟩
def entry1328 : Entry := ⟨Dict.k102,(.atom Dict.k102),fun _ _ => by code_refl⟩
def entry1329 : Entry := ⟨(.move 9 3),(.mul (.arg (.name .b)) (.sub (.add (.mul (.sub .one (.arg (.name .B))) red3733) (.mul (.arg (.name .B)) red17924)) (.mul red3404 red2816))),fun _ _ => by code_refl⟩
def entry1330 : Entry := ⟨(.move 9 4),red17822,fun _ _ => by code_refl⟩
def entry1331 : Entry := ⟨Dict.k107,(.atom Dict.k107),fun _ _ => by code_refl⟩
def entry1332 : Entry := ⟨Dict.k108,(.atom Dict.k108),fun _ _ => by code_refl⟩
def entry1333 : Entry := ⟨Dict.k109,(.atom Dict.k109),fun _ _ => by code_refl⟩
def entry1334 : Entry := ⟨Dict.k110,(.atom Dict.k110),fun _ _ => by code_refl⟩
def entry1335 : Entry := ⟨Dict.k111,(.atom Dict.k111),fun _ _ => by code_refl⟩
def entry1336 : Entry := ⟨Dict.k271,(.atom Dict.k271),fun _ _ => by code_refl⟩
def entry1337 : Entry := ⟨Dict.k272,(.atom Dict.k272),fun _ _ => by code_refl⟩
def entry1338 : Entry := ⟨(.power 0),(.mul red272 (.arg (.name .N))),fun _ _ => by code_refl⟩
def entry1339 : Entry := ⟨(.power 1),.zero,fun _ _ => by code_refl⟩
def entry1340 : Entry := ⟨(.power 2),(.atom Dict.k1),fun _ _ => by code_refl⟩
def entry1341 : Entry := ⟨Dict.k16,(.atom Dict.k16),fun _ _ => by code_refl⟩
def entry1342 : Entry := ⟨Dict.k17,(.atom Dict.k17),fun _ _ => by code_refl⟩
def entry1343 : Entry := ⟨Dict.k18,(.atom Dict.k18),fun _ _ => by code_refl⟩
def entry1344 : Entry := ⟨Dict.k19,(.atom Dict.k19),fun _ _ => by code_refl⟩
def entry1345 : Entry := ⟨Dict.k148,(.atom Dict.k148),fun _ _ => by code_refl⟩
def entry1346 : Entry := ⟨Dict.k164,(.atom Dict.k164),fun _ _ => by code_refl⟩
def entry1347 : Entry := ⟨Dict.k277,(.atom Dict.k277),fun _ _ => by code_refl⟩
def entry1348 : Entry := ⟨Dict.k264,(.atom Dict.k264),fun _ _ => by code_refl⟩
def entry1349 : Entry := ⟨Dict.k269,(.atom Dict.k269),fun _ _ => by code_refl⟩
def entry1350 : Entry := ⟨Dict.k270,(.atom Dict.k270),fun _ _ => by code_refl⟩
def entry1351 : Entry := ⟨(.top 0),(.mul red272 (.arg (.name .m))),fun _ _ => by code_refl⟩
def entry1352 : Entry := ⟨Dict.k263,(.atom Dict.k263),fun _ _ => by code_refl⟩
def entry1353 : Entry := ⟨Dict.k266,(.atom Dict.k266),fun _ _ => by code_refl⟩
def entry1354 : Entry := ⟨Dict.k273,(.atom Dict.k273),fun _ _ => by code_refl⟩
def entry1355 : Entry := ⟨Dict.k274,(.atom Dict.k274),fun _ _ => by code_refl⟩
def entry1356 : Entry := ⟨Dict.k275,(.atom Dict.k275),fun _ _ => by code_refl⟩
def entry1357 : Entry := ⟨Dict.k276,(.atom Dict.k276),fun _ _ => by code_refl⟩
def entry1358 : Entry := ⟨Dict.k1,(.atom Dict.k1),fun _ _ => by code_refl⟩
def entry1359 : Entry := ⟨Dict.k265,(.atom Dict.k265),fun _ _ => by code_refl⟩
def entry1360 : Entry := ⟨Dict.k267,(.atom Dict.k267),fun _ _ => by code_refl⟩
def entry1361 : Entry := ⟨Dict.k268,(.atom Dict.k268),fun _ _ => by code_refl⟩

#print axioms entry1361
end Erdos1020.Slice.Traces.Moments.Code
