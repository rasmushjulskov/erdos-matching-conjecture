import Erdos1020General.CodeReflexive

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def entry0 : Entry := ⟨Dict.k302,(.atom Dict.k302),fun _ _ => by code_refl⟩
def red4 : Term Key := (.mul .one (.mul .one (.atom Dict.k380)))
def entry1 : Entry := ⟨Dict.k380,(.mul .one red4),fun _ _ => by code_refl⟩
def red8 : Term Key := (.mul .one (.mul .one (.atom Dict.k376)))
def entry2 : Entry := ⟨Dict.k376,(.mul .one red8),fun _ _ => by code_refl⟩
def red12 : Term Key := (.mul .one (.mul .one (.atom Dict.k378)))
def entry3 : Entry := ⟨Dict.k378,(.mul .one red12),fun _ _ => by code_refl⟩
def red16 : Term Key := (.mul .one (.mul .one (.atom Dict.k374)))
def entry4 : Entry := ⟨Dict.k374,(.mul .one red16),fun _ _ => by code_refl⟩
def red20 : Term Key := (.mul .one (.mul .one (.atom Dict.k371)))
def entry5 : Entry := ⟨Dict.k371,(.mul .one red20),fun _ _ => by code_refl⟩
def red24 : Term Key := (.mul .one (.mul .one (.atom Dict.k367)))
def entry6 : Entry := ⟨Dict.k367,(.mul .one red24),fun _ _ => by code_refl⟩
def red28 : Term Key := (.mul .one (.mul .one (.atom Dict.k369)))
def entry7 : Entry := ⟨Dict.k369,(.mul .one red28),fun _ _ => by code_refl⟩
def red32 : Term Key := (.mul .one (.mul .one (.atom Dict.k365)))
def entry8 : Entry := ⟨Dict.k365,(.mul .one red32),fun _ _ => by code_refl⟩
def red36 : Term Key := (.mul .one (.mul .one (.atom Dict.k364)))
def entry9 : Entry := ⟨Dict.k364,(.mul .one red36),fun _ _ => by code_refl⟩
def red40 : Term Key := (.mul .one (.mul .one (.atom Dict.k362)))
def entry10 : Entry := ⟨Dict.k362,(.mul .one red40),fun _ _ => by code_refl⟩
def red44 : Term Key := (.mul .one (.mul .one (.atom Dict.k363)))
def entry11 : Entry := ⟨Dict.k363,(.mul .one red44),fun _ _ => by code_refl⟩
def red48 : Term Key := (.mul .one (.mul .one (.atom Dict.k359)))
def entry12 : Entry := ⟨Dict.k359,(.mul .one red48),fun _ _ => by code_refl⟩
def red52 : Term Key := (.mul .one (.mul .one (.atom Dict.k360)))
def entry13 : Entry := ⟨Dict.k360,(.mul .one red52),fun _ _ => by code_refl⟩
def red56 : Term Key := (.mul .one (.mul .one (.atom Dict.k278)))
def entry14 : Entry := ⟨Dict.k278,(.mul .one red56),fun _ _ => by code_refl⟩
def entry15 : Entry := ⟨(.bin .d 0 0 (.raw [2,1,1])),(.mul .one red44),fun _ _ => by code_refl⟩
def entry16 : Entry := ⟨(.bin .d 0 0 (.raw [2,1])),(.mul .one red52),fun _ _ => by code_refl⟩
def red60 : Term Key := (.mul .one (.mul .one (.atom Dict.k361)))
def entry17 : Entry := ⟨Dict.k361,(.mul .one red60),fun _ _ => by code_refl⟩
def red64 : Term Key := (.mul .one (.mul .one (.atom Dict.k284)))
def entry18 : Entry := ⟨Dict.k284,(.mul .one red64),fun _ _ => by code_refl⟩
def red68 : Term Key := (.mul .one (.mul .one (.atom Dict.k290)))
def entry19 : Entry := ⟨Dict.k290,(.mul .one red68),fun _ _ => by code_refl⟩
def red72 : Term Key := (.mul .one (.mul .one (.atom Dict.k296)))
def entry20 : Entry := ⟨Dict.k296,(.mul .one red72),fun _ _ => by code_refl⟩
def red77 : Term Key := (.mul .one (.mul .one (.sub .one (.atom Dict.k267))))
def entry21 : Entry := ⟨(.bin .d 0 0 (.raw [])),(.mul .one red77),fun _ _ => by code_refl⟩
def red81 : Term Key := (.mul .one (.mul .one (.atom Dict.k384)))
def entry22 : Entry := ⟨Dict.k384,(.mul .one red81),fun _ _ => by code_refl⟩
def red85 : Term Key := (.mul .one (.mul .one (.atom Dict.k382)))
def entry23 : Entry := ⟨Dict.k382,(.mul .one red85),fun _ _ => by code_refl⟩
def entry24 : Entry := ⟨(.bin .d 0 0 (.square .U .J)),(.mul .one red85),fun _ _ => by code_refl⟩
def red89 : Term Key := (.mul .one (.mul .one (.atom Dict.k373)))
def entry25 : Entry := ⟨Dict.k373,(.mul .one red89),fun _ _ => by code_refl⟩
def red93 : Term Key := (.mul .one (.mul .one (.atom Dict.k406)))
def entry26 : Entry := ⟨Dict.k406,(.mul .one red93),fun _ _ => by code_refl⟩
def red97 : Term Key := (.mul .one (.mul .one (.atom Dict.k402)))
def entry27 : Entry := ⟨Dict.k402,(.mul .one red97),fun _ _ => by code_refl⟩
def red101 : Term Key := (.mul .one (.mul .one (.atom Dict.k404)))
def entry28 : Entry := ⟨Dict.k404,(.mul .one red101),fun _ _ => by code_refl⟩
def red105 : Term Key := (.mul .one (.mul .one (.atom Dict.k400)))
def entry29 : Entry := ⟨Dict.k400,(.mul .one red105),fun _ _ => by code_refl⟩
def red109 : Term Key := (.mul .one (.mul .one (.atom Dict.k397)))
def entry30 : Entry := ⟨Dict.k397,(.mul .one red109),fun _ _ => by code_refl⟩
def red113 : Term Key := (.mul .one (.mul .one (.atom Dict.k393)))
def entry31 : Entry := ⟨Dict.k393,(.mul .one red113),fun _ _ => by code_refl⟩
def red117 : Term Key := (.mul .one (.mul .one (.atom Dict.k395)))
def entry32 : Entry := ⟨Dict.k395,(.mul .one red117),fun _ _ => by code_refl⟩
def red121 : Term Key := (.mul .one (.mul .one (.atom Dict.k391)))
def entry33 : Entry := ⟨Dict.k391,(.mul .one red121),fun _ _ => by code_refl⟩
def red125 : Term Key := (.mul .one (.mul .one (.atom Dict.k269)))
def entry34 : Entry := ⟨(.bin .d 1 0 (.raw [0])),(.mul (.mul (.arg (.name .r)) .one) red125),fun _ _ => by code_refl⟩
def red131 : Term Key := (.mul .one (.mul .one (.atom Dict.k390)))
def entry35 : Entry := ⟨Dict.k390,(.mul .one red131),fun _ _ => by code_refl⟩
def red135 : Term Key := (.mul .one (.mul .one (.atom Dict.k388)))
def entry36 : Entry := ⟨Dict.k388,(.mul .one red135),fun _ _ => by code_refl⟩
def red139 : Term Key := (.mul .one (.mul .one (.atom Dict.k389)))
def entry37 : Entry := ⟨Dict.k389,(.mul .one red139),fun _ _ => by code_refl⟩
def red143 : Term Key := (.mul .one (.mul .one (.atom Dict.k385)))
def entry38 : Entry := ⟨Dict.k385,(.mul .one red143),fun _ _ => by code_refl⟩
def red147 : Term Key := (.mul .one (.mul .one (.atom Dict.k386)))
def entry39 : Entry := ⟨Dict.k386,(.mul .one red147),fun _ _ => by code_refl⟩
def red151 : Term Key := (.mul .one (.mul .one (.atom Dict.k280)))
def entry40 : Entry := ⟨Dict.k280,(.mul .one red151),fun _ _ => by code_refl⟩
def entry41 : Entry := ⟨(.bin .d 1 0 (.raw [2,1,1])),(.mul .one red139),fun _ _ => by code_refl⟩
def entry42 : Entry := ⟨(.bin .d 1 0 (.raw [2,1])),(.mul .one red147),fun _ _ => by code_refl⟩
def red155 : Term Key := (.mul .one (.mul .one (.atom Dict.k387)))
def entry43 : Entry := ⟨Dict.k387,(.mul .one red155),fun _ _ => by code_refl⟩
def red159 : Term Key := (.mul .one (.mul .one (.atom Dict.k286)))
def entry44 : Entry := ⟨Dict.k286,(.mul .one red159),fun _ _ => by code_refl⟩
def entry45 : Entry := ⟨Dict.k292,(.mul .one (.mul .one (.mul .one (.atom Dict.k292)))),fun _ _ => by code_refl⟩
def entry46 : Entry := ⟨Dict.k298,(.mul .one (.mul .one (.mul .one (.atom Dict.k298)))),fun _ _ => by code_refl⟩
def entry47 : Entry := ⟨(.bin .d 1 0 (.raw [])),(.mul .one red125),fun _ _ => by code_refl⟩
def red172 : Term Key := (.mul .one (.mul .one (.atom Dict.k410)))
def entry48 : Entry := ⟨Dict.k410,(.mul .one red172),fun _ _ => by code_refl⟩
def red176 : Term Key := (.mul .one (.mul .one (.atom Dict.k408)))
def entry49 : Entry := ⟨Dict.k408,(.mul .one red176),fun _ _ => by code_refl⟩
def entry50 : Entry := ⟨(.bin .d 1 0 (.square .U .J)),(.mul .one red176),fun _ _ => by code_refl⟩
def red180 : Term Key := (.mul .one (.mul .one (.atom Dict.k399)))
def entry51 : Entry := ⟨Dict.k399,(.mul .one red180),fun _ _ => by code_refl⟩
def red184 : Term Key := (.mul .one (.mul .one (.atom Dict.k430)))
def entry52 : Entry := ⟨Dict.k430,(.mul .one red184),fun _ _ => by code_refl⟩
def red188 : Term Key := (.mul .one (.mul .one (.atom Dict.k417)))
def entry53 : Entry := ⟨Dict.k417,(.mul .one red188),fun _ _ => by code_refl⟩
def red192 : Term Key := (.mul .one (.mul .one (.atom Dict.k428)))
def entry54 : Entry := ⟨Dict.k428,(.mul .one red192),fun _ _ => by code_refl⟩
def red196 : Term Key := (.mul .one (.mul .one (.atom Dict.k415)))
def entry55 : Entry := ⟨Dict.k415,(.mul .one red196),fun _ _ => by code_refl⟩
def red200 : Term Key := (.mul .one (.mul .one (.atom Dict.k426)))
def entry56 : Entry := ⟨Dict.k426,(.mul .one red200),fun _ _ => by code_refl⟩
def red204 : Term Key := (.mul .one (.mul .one (.atom Dict.k413)))
def entry57 : Entry := ⟨Dict.k413,(.mul .one red204),fun _ _ => by code_refl⟩
def red208 : Term Key := (.mul .one (.mul .one (.atom Dict.k425)))
def entry58 : Entry := ⟨Dict.k425,(.mul .one red208),fun _ _ => by code_refl⟩
def red212 : Term Key := (.mul .one (.mul .one (.atom Dict.k411)))
def entry59 : Entry := ⟨Dict.k411,(.mul .one red212),fun _ _ => by code_refl⟩
def entry60 : Entry := ⟨(.bin .d 1 1 (.raw [2,1])),(.mul .one red208),fun _ _ => by code_refl⟩
def red216 : Term Key := (.mul .one (.mul .one (.atom Dict.k412)))
def entry61 : Entry := ⟨Dict.k412,(.mul .one red216),fun _ _ => by code_refl⟩
def red220 : Term Key := (.mul .one (.mul .one (.atom Dict.k281)))
def entry62 : Entry := ⟨Dict.k281,(.mul .one red220),fun _ _ => by code_refl⟩
def red224 : Term Key := (.mul .one (.mul .one (.atom Dict.k424)))
def entry63 : Entry := ⟨Dict.k424,(.mul .one red224),fun _ _ => by code_refl⟩
def red228 : Term Key := (.mul .one (.mul .one (.atom Dict.k422)))
def entry64 : Entry := ⟨Dict.k422,(.mul .one red228),fun _ _ => by code_refl⟩
def red232 : Term Key := (.mul .one (.mul .one (.atom Dict.k420)))
def entry65 : Entry := ⟨Dict.k420,(.mul .one red232),fun _ _ => by code_refl⟩
def red236 : Term Key := (.mul .one (.mul .one (.atom Dict.k418)))
def entry66 : Entry := ⟨Dict.k418,(.mul .one red236),fun _ _ => by code_refl⟩
def red240 : Term Key := (.mul .one (.mul .one (.atom Dict.k419)))
def entry67 : Entry := ⟨Dict.k419,(.mul .one red240),fun _ _ => by code_refl⟩
def red244 : Term Key := (.mul .one (.mul .one (.atom Dict.k287)))
def entry68 : Entry := ⟨Dict.k287,(.mul .one red244),fun _ _ => by code_refl⟩
def red248 : Term Key := (.mul .one (.mul .one (.atom Dict.k431)))
def entry69 : Entry := ⟨Dict.k431,(.mul .one red248),fun _ _ => by code_refl⟩
def red252 : Term Key := (.mul .one (.mul .one (.atom Dict.k293)))
def entry70 : Entry := ⟨Dict.k293,(.mul .one red252),fun _ _ => by code_refl⟩
def red256 : Term Key := (.mul .one (.mul .one (.atom Dict.k299)))
def entry71 : Entry := ⟨Dict.k299,(.mul .one red256),fun _ _ => by code_refl⟩
def red263 : Term Key := (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 0)) .one) .zero)) red77)
def entry72 : Entry := ⟨(.bin .g 0 0 (.raw [0])),(.mul (.mul (.arg (.name .r)) .one) red263),fun _ _ => by code_refl⟩
def red272 : Term Key := (.div (.mul (.arg (.name .r)) (.sub (.arg (.name .N)) (.arg (.name .r)))) (.mul (.arg (.name .N)) (.sub (.arg (.name .N)) .one)))
def red273 : Term Key := (.div (.sub .zero (.atom Dict.k263)) red272)
def red280 : Term Key := (.sub (.mul .one (.add (.mul (.arg (.prob .tail .here 1)) (.sub (.mul red273 .one) .zero)) .zero)) red56)
def entry73 : Entry := ⟨(.bin .g 0 0 (.raw [1])),(.mul .one red280),fun _ _ => by code_refl⟩
def red285 : Term Key := (.div (.sub (.atom Dict.k1) (.atom Dict.k266)) red272)
def red289 : Term Key := (.add (.mul (.arg (.prob .tail .here 1)) (.sub (.mul red285 .one) .zero)) .zero)
def entry74 : Entry := ⟨(.bin .g 0 0 (.raw [2])),(.mul .one (.sub (.mul .one red289) red64)),fun _ _ => by code_refl⟩
def red296 : Term Key := (.div (.sub (.atom Dict.k16) (.atom Dict.k273)) red272)
def red300 : Term Key := (.add (.mul (.arg (.prob .tail .here 1)) (.sub (.mul red296 .one) .zero)) .zero)
def entry75 : Entry := ⟨(.bin .g 0 0 (.raw [3])),(.mul .one (.sub (.mul .one red300) red68)),fun _ _ => by code_refl⟩
def red307 : Term Key := (.div (.sub (.atom Dict.k17) (.atom Dict.k274)) red272)
def red311 : Term Key := (.add (.mul (.arg (.prob .tail .here 1)) (.sub (.mul red307 .one) .zero)) .zero)
def entry76 : Entry := ⟨(.bin .g 0 0 (.raw [4])),(.mul .one (.sub (.mul .one red311) red72)),fun _ _ => by code_refl⟩
def entry77 : Entry := ⟨(.bin .g 0 0 (.raw [])),(.mul .one red263),fun _ _ => by code_refl⟩
def red321 : Term Key := (.div (.mul red272 (.arg (.name .m))) (.mul red272 (.arg (.name .m))))
def red320 : Term Key := (.add (.mul (.arg (.prob .tail .prev 0)) .one) .zero)
def red325 : Term Key := (.sub (.mul .one (.add (.mul red321 red320) .zero)) red125)
def entry78 : Entry := ⟨(.bin .g 1 0 (.raw [0])),(.mul (.mul (.arg (.name .r)) .one) red325),fun _ _ => by code_refl⟩
def red329 : Term Key := (.add (.mul (.arg (.prob .tail .prev 1)) (.sub (.mul red273 .one) .zero)) .zero)
def red331 : Term Key := (.div (.atom Dict.k263) (.mul red272 (.arg (.name .m))))
def red333 : Term Key := (.add (.mul red331 red320) .zero)
def red336 : Term Key := (.sub (.mul .one (.add (.mul red321 red329) red333)) red151)
def entry79 : Entry := ⟨(.bin .g 1 0 (.raw [1])),(.mul .one red336),fun _ _ => by code_refl⟩
def red339 : Term Key := (.add (.mul (.arg (.prob .tail .prev 1)) (.sub (.mul red285 .one) .zero)) .zero)
def red341 : Term Key := (.div (.atom Dict.k266) (.mul red272 (.arg (.name .m))))
def red343 : Term Key := (.add (.mul red341 red320) .zero)
def red346 : Term Key := (.sub (.mul .one (.add (.mul red321 red339) red343)) red159)
def entry80 : Entry := ⟨(.bin .g 1 0 (.raw [2])),(.mul .one red346),fun _ _ => by code_refl⟩
def entry81 : Entry := ⟨(.bin .g 1 0 (.raw [])),(.mul .one red325),fun _ _ => by code_refl⟩
def entry82 : Entry := ⟨(.bin .g 1 1 (.raw [])),(.mul .one (.sub (.mul .one red333) red220)),fun _ _ => by code_refl⟩
def entry83 : Entry := ⟨(.bin .g 1 2 (.raw [])),(.mul .one (.sub (.mul .one red343) red244)),fun _ _ => by code_refl⟩
def red357 : Term Key := (.mul .one (.mul .one (.atom Dict.k440)))
def entry84 : Entry := ⟨Dict.k440,(.mul .one red357),fun _ _ => by code_refl⟩
def red361 : Term Key := (.mul .one (.mul .one (.atom Dict.k438)))
def entry85 : Entry := ⟨Dict.k438,(.mul .one red361),fun _ _ => by code_refl⟩
def red365 : Term Key := (.mul .one (.mul .one (.atom Dict.k439)))
def entry86 : Entry := ⟨Dict.k439,(.mul .one red365),fun _ _ => by code_refl⟩
def red369 : Term Key := (.mul .one (.mul .one (.atom Dict.k437)))
def entry87 : Entry := ⟨Dict.k437,(.mul .one red369),fun _ _ => by code_refl⟩
def red373 : Term Key := (.mul .one (.mul .one (.atom Dict.k435)))
def entry88 : Entry := ⟨Dict.k435,(.mul .one red373),fun _ _ => by code_refl⟩
def red377 : Term Key := (.mul .one (.mul .one (.atom Dict.k433)))
def entry89 : Entry := ⟨Dict.k433,(.mul .one red377),fun _ _ => by code_refl⟩
def red381 : Term Key := (.mul .one (.mul .one (.atom Dict.k434)))
def entry90 : Entry := ⟨Dict.k434,(.mul .one red381),fun _ _ => by code_refl⟩
def red385 : Term Key := (.mul .one (.mul .one (.atom Dict.k432)))
def entry91 : Entry := ⟨Dict.k432,(.mul .one red385),fun _ _ => by code_refl⟩
def red389 : Term Key := (.mul .one (.mul .one (.atom Dict.k268)))
def entry92 : Entry := ⟨(.bin .h 0 0 (.raw [0])),(.mul (.mul (.arg (.rank .prev)) .one) red389),fun _ _ => by code_refl⟩
def red395 : Term Key := (.mul .one (.mul .one (.atom Dict.k313)))
def entry93 : Entry := ⟨Dict.k313,(.mul .one red395),fun _ _ => by code_refl⟩
def red399 : Term Key := (.mul .one (.mul .one (.atom Dict.k310)))
def entry94 : Entry := ⟨Dict.k310,(.mul .one red399),fun _ _ => by code_refl⟩
def red403 : Term Key := (.mul .one (.mul .one (.atom Dict.k311)))
def entry95 : Entry := ⟨Dict.k311,(.mul .one red403),fun _ _ => by code_refl⟩
def red407 : Term Key := (.mul .one (.mul .one (.atom Dict.k307)))
def entry96 : Entry := ⟨Dict.k307,(.mul .one red407),fun _ _ => by code_refl⟩
def red411 : Term Key := (.mul .one (.mul .one (.atom Dict.k308)))
def entry97 : Entry := ⟨Dict.k308,(.mul .one red411),fun _ _ => by code_refl⟩
def entry98 : Entry := ⟨Dict.k312,(.mul .one (.mul .one (.mul .one (.atom Dict.k312)))),fun _ _ => by code_refl⟩
def red419 : Term Key := (.mul .one (.mul .one (.atom Dict.k279)))
def entry99 : Entry := ⟨Dict.k279,(.mul .one red419),fun _ _ => by code_refl⟩
def entry100 : Entry := ⟨(.bin .h 0 0 (.raw [2,1,1])),(.mul .one red403),fun _ _ => by code_refl⟩
def entry101 : Entry := ⟨(.bin .h 0 0 (.raw [2,1])),(.mul .one red411),fun _ _ => by code_refl⟩
def red423 : Term Key := (.mul .one (.mul .one (.atom Dict.k309)))
def entry102 : Entry := ⟨Dict.k309,(.mul .one red423),fun _ _ => by code_refl⟩
def red427 : Term Key := (.mul .one (.mul .one (.atom Dict.k285)))
def entry103 : Entry := ⟨Dict.k285,(.mul .one red427),fun _ _ => by code_refl⟩
def entry104 : Entry := ⟨Dict.k291,(.mul .one (.mul .one (.mul .one (.atom Dict.k291)))),fun _ _ => by code_refl⟩
def entry105 : Entry := ⟨Dict.k297,(.mul .one (.mul .one (.mul .one (.atom Dict.k297)))),fun _ _ => by code_refl⟩
def entry106 : Entry := ⟨(.bin .h 0 0 (.raw [])),(.mul .one red389),fun _ _ => by code_refl⟩
def red440 : Term Key := (.mul .one (.mul .one (.atom Dict.k442)))
def entry107 : Entry := ⟨Dict.k442,(.mul .one red440),fun _ _ => by code_refl⟩
def red444 : Term Key := (.mul .one (.mul .one (.atom Dict.k441)))
def entry108 : Entry := ⟨Dict.k441,(.mul .one red444),fun _ _ => by code_refl⟩
def entry109 : Entry := ⟨(.bin .h 0 0 (.square .U .J)),(.mul .one red444),fun _ _ => by code_refl⟩
def red448 : Term Key := (.mul .one (.mul .one (.atom Dict.k436)))
def entry110 : Entry := ⟨Dict.k436,(.mul .one red448),fun _ _ => by code_refl⟩
def red452 : Term Key := (.mul .one (.mul .one (.atom Dict.k451)))
def entry111 : Entry := ⟨Dict.k451,(.mul .one red452),fun _ _ => by code_refl⟩
def red456 : Term Key := (.mul .one (.mul .one (.atom Dict.k449)))
def entry112 : Entry := ⟨Dict.k449,(.mul .one red456),fun _ _ => by code_refl⟩
def red460 : Term Key := (.mul .one (.mul .one (.atom Dict.k450)))
def entry113 : Entry := ⟨Dict.k450,(.mul .one red460),fun _ _ => by code_refl⟩
def red464 : Term Key := (.mul .one (.mul .one (.atom Dict.k448)))
def entry114 : Entry := ⟨Dict.k448,(.mul .one red464),fun _ _ => by code_refl⟩
def red468 : Term Key := (.mul .one (.mul .one (.atom Dict.k446)))
def entry115 : Entry := ⟨Dict.k446,(.mul .one red468),fun _ _ => by code_refl⟩
def red472 : Term Key := (.mul .one (.mul .one (.atom Dict.k444)))
def entry116 : Entry := ⟨Dict.k444,(.mul .one red472),fun _ _ => by code_refl⟩

#print axioms entry116
end Erdos1020.Slice.Traces.Moments.Code
