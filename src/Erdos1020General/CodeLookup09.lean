import Erdos1020General.CodeLookup08

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def entry586 : Entry := ⟨(.moment .d (.raw [2,2,1,2])),red10833,fun _ _ => by code_refl⟩
def entry587 : Entry := ⟨(.moment .d (.raw [2,2,1,3])),red10894,fun _ _ => by code_refl⟩
def entry588 : Entry := ⟨(.moment .d (.raw [2,2,1])),red10842,fun _ _ => by code_refl⟩
def red10926 : Term Key := (.add red4988 (.add red4999 (.add red5001 (.add red5001 red5004))))
def red10940 : Term Key := (.mul .one (.mul .one (.atom Dict.k225)))
def entry589 : Entry := ⟨(.moment .d (.raw [2,2,2,2])),(.mul .one (.sub (.mul .one (.add red4954 (.add red4979 (.add red4986 (.add red4988 (.add red4986 (.add red4997 (.add red4999 (.add red4988 (.add red4999 (.add red5001 red10926))))))))))) red10940)),fun _ _ => by code_refl⟩
def red10950 : Term Key := (.mul .one (.mul .one (.atom Dict.k224)))
def entry590 : Entry := ⟨(.moment .d (.raw [2,2,2])),(.mul .one (.sub (.mul .one (.add red10123 (.add red10130 (.add red10131 (.add red10131 red2512))))) red10950)),fun _ _ => by code_refl⟩
def red10960 : Term Key := (.mul .one (.mul .one (.atom Dict.k227)))
def red10962 : Term Key := (.mul .one (.sub (.mul .one (.add red9200 (.add red9209 (.add red9211 (.add red9211 red9214))))) red10960))
def entry591 : Entry := ⟨(.moment .d (.raw [2,2,3])),red10962,fun _ _ => by code_refl⟩
def red10966 : Term Key := (.mul .one (.mul .one (.atom Dict.k236)))
def red10968 : Term Key := (.mul .one (.sub (.mul .one red10926) red10966))
def entry592 : Entry := ⟨(.moment .d (.raw [2,2,4])),red10968,fun _ _ => by code_refl⟩
def entry593 : Entry := ⟨(.moment .d (.raw [2,2])),(.mul .one (.sub red2240 red2760)),fun _ _ => by code_refl⟩
def red10972 : Term Key := (.mul .one (.sub red2500 red2776))
def entry594 : Entry := ⟨(.moment .d (.raw [2,3])),red10972,fun _ _ => by code_refl⟩
def red10976 : Term Key := (.mul .one (.mul .one (.atom Dict.k235)))
def red10978 : Term Key := (.mul .one (.sub (.mul .one (.add red10131 red2512)) red10976))
def entry595 : Entry := ⟨(.moment .d (.raw [2,4])),red10978,fun _ _ => by code_refl⟩
def entry596 : Entry := ⟨(.moment .d (.raw [2])),(.mul .one (.sub (.mul .one red2208) (.mul .one red2750))),fun _ _ => by code_refl⟩
def entry597 : Entry := ⟨(.moment .d (.raw [3,1,1,1,1])),red10592,fun _ _ => by code_refl⟩
def entry598 : Entry := ⟨(.moment .d (.raw [3,1,1,1])),red10657,fun _ _ => by code_refl⟩
def entry599 : Entry := ⟨(.moment .d (.raw [3,1,1,2])),red10794,fun _ _ => by code_refl⟩
def entry600 : Entry := ⟨(.moment .d (.raw [3,1,1])),red10806,fun _ _ => by code_refl⟩
def entry601 : Entry := ⟨(.moment .d (.raw [3,1,2])),red10851,fun _ _ => by code_refl⟩
def entry602 : Entry := ⟨(.moment .d (.raw [3,1,3])),red10903,fun _ _ => by code_refl⟩
def entry603 : Entry := ⟨(.moment .d (.raw [3,1])),red10914,fun _ _ => by code_refl⟩
def entry604 : Entry := ⟨(.moment .d (.raw [3,2,2])),red10962,fun _ _ => by code_refl⟩
def entry605 : Entry := ⟨(.moment .d (.raw [3,2])),red10972,fun _ _ => by code_refl⟩
def entry606 : Entry := ⟨(.moment .d (.raw [3,3])),(.mul .one (.sub red2514 red2823)),fun _ _ => by code_refl⟩
def red10987 : Term Key := (.mul .one (.mul .one (.atom Dict.k237)))
def red10989 : Term Key := (.mul .one (.sub (.mul .one (.add red9210 red9214)) red10987))
def entry607 : Entry := ⟨(.moment .d (.raw [3,4])),red10989,fun _ _ => by code_refl⟩
def entry608 : Entry := ⟨(.moment .d (.raw [3])),(.mul .one (.sub (.mul .one red2224) (.mul .one red2811))),fun _ _ => by code_refl⟩
def entry609 : Entry := ⟨(.moment .d (.raw [4,1,1,1,1])),red10598,fun _ _ => by code_refl⟩
def entry610 : Entry := ⟨(.moment .d (.raw [4,1,1,1])),red10663,fun _ _ => by code_refl⟩
def entry611 : Entry := ⟨(.moment .d (.raw [4,1,1,2])),red10800,fun _ _ => by code_refl⟩
def entry612 : Entry := ⟨(.moment .d (.raw [4,1,1])),red10812,fun _ _ => by code_refl⟩
def entry613 : Entry := ⟨(.moment .d (.raw [4,1,2])),red10857,fun _ _ => by code_refl⟩
def entry614 : Entry := ⟨(.moment .d (.raw [4,1,3])),red10912,fun _ _ => by code_refl⟩
def entry615 : Entry := ⟨(.moment .d (.raw [4,1])),red10920,fun _ _ => by code_refl⟩
def entry616 : Entry := ⟨(.moment .d (.raw [4,2,2])),red10968,fun _ _ => by code_refl⟩
def entry617 : Entry := ⟨(.moment .d (.raw [4,2])),red10978,fun _ _ => by code_refl⟩
def entry618 : Entry := ⟨(.moment .d (.raw [4,3])),red10989,fun _ _ => by code_refl⟩
def red10996 : Term Key := (.mul .one (.mul .one (.atom Dict.k238)))
def entry619 : Entry := ⟨(.moment .d (.raw [4,4])),(.mul .one (.sub (.mul .one (.add red4999 red5004)) red10996)),fun _ _ => by code_refl⟩
def entry620 : Entry := ⟨(.moment .d (.raw [4])),(.mul .one (.sub (.mul .one red2238) (.mul .one red3422))),fun _ _ => by code_refl⟩
def entry621 : Entry := ⟨(.moment .d (.raw [])),(.mul .one (.sub (.mul .one red3048) (.mul .one red2546))),fun _ _ => by code_refl⟩
def red11008 : Term Key := (.mul .one (.mul .one (.atom Dict.k9)))
def entry622 : Entry := ⟨Dict.k9,(.mul .one red11008),fun _ _ => by code_refl⟩
def red11012 : Term Key := (.mul .one (.mul .one (.atom Dict.k12)))
def entry623 : Entry := ⟨Dict.k12,(.mul .one red11012),fun _ _ => by code_refl⟩
def entry624 : Entry := ⟨(.moment .d (.square .U .J)),(.mul .one red11012),fun _ _ => by code_refl⟩
def red11016 : Term Key := (.mul .one (.mul .one (.atom Dict.k15)))
def entry625 : Entry := ⟨Dict.k15,(.mul .one red11016),fun _ _ => by code_refl⟩
def entry626 : Entry := ⟨Dict.k212,(.mul .one red3252),fun _ _ => by code_refl⟩
def entry627 : Entry := ⟨Dict.k206,(.mul .one red3280),fun _ _ => by code_refl⟩
def entry628 : Entry := ⟨Dict.k243,(.mul .one red3290),fun _ _ => by code_refl⟩
def entry629 : Entry := ⟨Dict.k122,(.mul .one red3308),fun _ _ => by code_refl⟩
def entry630 : Entry := ⟨Dict.k207,(.mul .one red3318),fun _ _ => by code_refl⟩
def entry631 : Entry := ⟨Dict.k244,(.mul .one red3328),fun _ _ => by code_refl⟩
def entry632 : Entry := ⟨Dict.k90,(.mul .one red3342),fun _ _ => by code_refl⟩
def entry633 : Entry := ⟨Dict.k245,(.mul .one red3354),fun _ _ => by code_refl⟩
def entry634 : Entry := ⟨Dict.k97,(.mul .one red3364),fun _ _ => by code_refl⟩
def entry635 : Entry := ⟨Dict.k105,(.mul .one red3374),fun _ _ => by code_refl⟩
def entry636 : Entry := ⟨Dict.k246,(.mul .one red3384),fun _ _ => by code_refl⟩
def entry637 : Entry := ⟨(.moment .g (.field .J [])),(.mul .one red3411),fun _ _ => by code_refl⟩
def entry638 : Entry := ⟨Dict.k211,(.mul .one red3609),fun _ _ => by code_refl⟩
def entry639 : Entry := ⟨Dict.k204,(.mul .one red3630),fun _ _ => by code_refl⟩
def entry640 : Entry := ⟨Dict.k239,(.mul .one red3642),fun _ _ => by code_refl⟩
def entry641 : Entry := ⟨Dict.k120,(.mul .one red3658),fun _ _ => by code_refl⟩
def entry642 : Entry := ⟨Dict.k205,(.mul .one red3670),fun _ _ => by code_refl⟩
def entry643 : Entry := ⟨Dict.k240,(.mul .one red3682),fun _ _ => by code_refl⟩
def entry644 : Entry := ⟨Dict.k88,(.mul .one red3696),fun _ _ => by code_refl⟩
def entry645 : Entry := ⟨Dict.k241,(.mul .one red3709),fun _ _ => by code_refl⟩
def entry646 : Entry := ⟨Dict.k95,(.mul .one red3721),fun _ _ => by code_refl⟩
def entry647 : Entry := ⟨Dict.k103,(.mul .one red3733),fun _ _ => by code_refl⟩
def entry648 : Entry := ⟨Dict.k242,(.mul .one red3745),fun _ _ => by code_refl⟩
def entry649 : Entry := ⟨Dict.k4,(.mul .one red3759),fun _ _ => by code_refl⟩
def entry650 : Entry := ⟨Dict.k213,(.mul .one red9147),fun _ _ => by code_refl⟩
def entry651 : Entry := ⟨Dict.k208,(.mul .one red10094),fun _ _ => by code_refl⟩
def entry652 : Entry := ⟨Dict.k214,(.mul .one red10100),fun _ _ => by code_refl⟩
def entry653 : Entry := ⟨Dict.k197,(.mul .one red10338),fun _ _ => by code_refl⟩
def entry654 : Entry := ⟨Dict.k209,(.mul .one red10344),fun _ _ => by code_refl⟩
def entry655 : Entry := ⟨Dict.k217,(.mul .one red10350),fun _ _ => by code_refl⟩
def entry656 : Entry := ⟨Dict.k196,(.mul .one red10421),fun _ _ => by code_refl⟩
def entry657 : Entry := ⟨Dict.k215,(.mul .one red10578),fun _ _ => by code_refl⟩
def entry658 : Entry := ⟨Dict.k199,(.mul .one red10584),fun _ _ => by code_refl⟩
def entry659 : Entry := ⟨Dict.k210,(.mul .one red10590),fun _ _ => by code_refl⟩
def entry660 : Entry := ⟨Dict.k231,(.mul .one red10596),fun _ _ => by code_refl⟩
def entry661 : Entry := ⟨Dict.k45,(.mul .one red10600),fun _ _ => by code_refl⟩
def entry662 : Entry := ⟨Dict.k216,(.mul .one red10643),fun _ _ => by code_refl⟩
def entry663 : Entry := ⟨Dict.k218,(.mul .one red10707),fun _ _ => by code_refl⟩
def entry664 : Entry := ⟨Dict.k198,(.mul .one red10649),fun _ _ => by code_refl⟩
def entry665 : Entry := ⟨Dict.k202,(.mul .one red10655),fun _ _ => by code_refl⟩
def entry666 : Entry := ⟨Dict.k230,(.mul .one red10661),fun _ _ => by code_refl⟩
def entry667 : Entry := ⟨Dict.k41,(.mul .one red2307),fun _ _ => by code_refl⟩
def entry668 : Entry := ⟨Dict.k221,(.mul .one red10760),fun _ _ => by code_refl⟩
def entry669 : Entry := ⟨Dict.k200,(.mul .one red10776),fun _ _ => by code_refl⟩
def entry670 : Entry := ⟨Dict.k219,(.mul .one red10792),fun _ _ => by code_refl⟩
def entry671 : Entry := ⟨Dict.k232,(.mul .one red10798),fun _ _ => by code_refl⟩
def entry672 : Entry := ⟨Dict.k42,(.mul .one red2379),fun _ _ => by code_refl⟩
def entry673 : Entry := ⟨Dict.k220,(.mul .one red10873),fun _ _ => by code_refl⟩
def entry674 : Entry := ⟨Dict.k43,(.mul .one red2429),fun _ _ => by code_refl⟩
def entry675 : Entry := ⟨Dict.k229,(.mul .one red10810),fun _ _ => by code_refl⟩
def entry676 : Entry := ⟨Dict.k29,(.mul .one red2353),fun _ _ => by code_refl⟩
def entry677 : Entry := ⟨Dict.k222,(.mul .one red10831),fun _ _ => by code_refl⟩
def entry678 : Entry := ⟨Dict.k223,(.mul .one red10892),fun _ _ => by code_refl⟩
def entry679 : Entry := ⟨Dict.k201,(.mul .one red10840),fun _ _ => by code_refl⟩
def entry680 : Entry := ⟨Dict.k203,(.mul .one red10849),fun _ _ => by code_refl⟩
def entry681 : Entry := ⟨Dict.k233,(.mul .one red10855),fun _ _ => by code_refl⟩
def entry682 : Entry := ⟨Dict.k30,(.mul .one red2694),fun _ _ => by code_refl⟩
def entry683 : Entry := ⟨Dict.k226,(.mul .one red10901),fun _ _ => by code_refl⟩
def entry684 : Entry := ⟨Dict.k234,(.mul .one red10910),fun _ _ => by code_refl⟩
def entry685 : Entry := ⟨Dict.k31,(.mul .one red2715),fun _ _ => by code_refl⟩
def entry686 : Entry := ⟨Dict.k228,(.mul .one red10918),fun _ _ => by code_refl⟩
def entry687 : Entry := ⟨Dict.k225,(.mul .one red10940),fun _ _ => by code_refl⟩
def entry688 : Entry := ⟨Dict.k224,(.mul .one red10950),fun _ _ => by code_refl⟩
def entry689 : Entry := ⟨Dict.k227,(.mul .one red10960),fun _ _ => by code_refl⟩
def entry690 : Entry := ⟨Dict.k236,(.mul .one red10966),fun _ _ => by code_refl⟩
def entry691 : Entry := ⟨Dict.k33,(.mul .one red2760),fun _ _ => by code_refl⟩
def entry692 : Entry := ⟨Dict.k35,(.mul .one red2776),fun _ _ => by code_refl⟩
def entry693 : Entry := ⟨Dict.k235,(.mul .one red10976),fun _ _ => by code_refl⟩
def entry694 : Entry := ⟨Dict.k38,(.mul .one red2823),fun _ _ => by code_refl⟩
def entry695 : Entry := ⟨Dict.k237,(.mul .one red10987),fun _ _ => by code_refl⟩
def entry696 : Entry := ⟨Dict.k238,(.mul .one red10996),fun _ _ => by code_refl⟩
def entry697 : Entry := ⟨(.moment .g (.raw [])),(.mul .one (.mul .one red2546)),fun _ _ => by code_refl⟩
def red11092 : Term Key := (.mul .one (.mul .one (.atom Dict.k254)))
def entry698 : Entry := ⟨Dict.k254,(.mul .one red11092),fun _ _ => by code_refl⟩
def red11096 : Term Key := (.mul .one (.mul .one (.atom Dict.k250)))
def entry699 : Entry := ⟨Dict.k250,(.mul .one red11096),fun _ _ => by code_refl⟩
def red11100 : Term Key := (.mul .one (.mul .one (.atom Dict.k259)))
def entry700 : Entry := ⟨Dict.k259,(.mul .one red11100),fun _ _ => by code_refl⟩
def red11104 : Term Key := (.mul .one (.mul .one (.atom Dict.k85)))
def entry701 : Entry := ⟨Dict.k85,(.mul .one red11104),fun _ _ => by code_refl⟩
def red11108 : Term Key := (.mul .one (.mul .one (.atom Dict.k251)))
def entry702 : Entry := ⟨Dict.k251,(.mul .one red11108),fun _ _ => by code_refl⟩
def red11112 : Term Key := (.mul .one (.mul .one (.atom Dict.k260)))
def entry703 : Entry := ⟨Dict.k260,(.mul .one red11112),fun _ _ => by code_refl⟩
def red11116 : Term Key := (.mul .one (.mul .one (.atom Dict.k82)))
def entry704 : Entry := ⟨Dict.k82,(.mul .one red11116),fun _ _ => by code_refl⟩
def entry705 : Entry := ⟨(.moment .h (.field .J [2,1,1])),(.mul .one red11100),fun _ _ => by code_refl⟩
def entry706 : Entry := ⟨(.moment .h (.field .J [2,1])),(.mul .one red11108),fun _ _ => by code_refl⟩
def red11120 : Term Key := (.mul .one (.mul .one (.atom Dict.k261)))
def entry707 : Entry := ⟨Dict.k261,(.mul .one red11120),fun _ _ => by code_refl⟩
def red11124 : Term Key := (.mul .one (.mul .one (.atom Dict.k113)))
def entry708 : Entry := ⟨Dict.k113,(.mul .one red11124),fun _ _ => by code_refl⟩
def red11128 : Term Key := (.mul .one (.mul .one (.atom Dict.k252)))
def entry709 : Entry := ⟨Dict.k252,(.mul .one red11128),fun _ _ => by code_refl⟩
def red11132 : Term Key := (.mul .one (.mul .one (.atom Dict.k262)))
def entry710 : Entry := ⟨Dict.k262,(.mul .one red11132),fun _ _ => by code_refl⟩
def red11134 : Term Key := (.mul .one (.mul .one (.atom Dict.k6)))
def entry711 : Entry := ⟨(.moment .h (.field .J [])),(.mul .one red11134),fun _ _ => by code_refl⟩
def red11138 : Term Key := (.mul .one (.mul .one (.atom Dict.k253)))
def entry712 : Entry := ⟨Dict.k253,(.mul .one red11138),fun _ _ => by code_refl⟩
def red11142 : Term Key := (.mul .one (.mul .one (.atom Dict.k247)))
def entry713 : Entry := ⟨Dict.k247,(.mul .one red11142),fun _ _ => by code_refl⟩
def red11146 : Term Key := (.mul .one (.mul .one (.atom Dict.k255)))
def entry714 : Entry := ⟨Dict.k255,(.mul .one red11146),fun _ _ => by code_refl⟩
def red11150 : Term Key := (.mul .one (.mul .one (.atom Dict.k84)))
def entry715 : Entry := ⟨Dict.k84,(.mul .one red11150),fun _ _ => by code_refl⟩
def red11154 : Term Key := (.mul .one (.mul .one (.atom Dict.k248)))
def entry716 : Entry := ⟨Dict.k248,(.mul .one red11154),fun _ _ => by code_refl⟩
def red11158 : Term Key := (.mul .one (.mul .one (.atom Dict.k256)))
def entry717 : Entry := ⟨Dict.k256,(.mul .one red11158),fun _ _ => by code_refl⟩
def red11162 : Term Key := (.mul .one (.mul .one (.atom Dict.k81)))
def entry718 : Entry := ⟨Dict.k81,(.mul .one red11162),fun _ _ => by code_refl⟩
def entry719 : Entry := ⟨(.moment .h (.field .U [2,1,1])),(.mul .one red11146),fun _ _ => by code_refl⟩
def entry720 : Entry := ⟨(.moment .h (.field .U [2,1])),(.mul .one red11154),fun _ _ => by code_refl⟩
def red11166 : Term Key := (.mul .one (.mul .one (.atom Dict.k257)))
def entry721 : Entry := ⟨Dict.k257,(.mul .one red11166),fun _ _ => by code_refl⟩
def red11170 : Term Key := (.mul .one (.mul .one (.atom Dict.k112)))
def entry722 : Entry := ⟨Dict.k112,(.mul .one red11170),fun _ _ => by code_refl⟩
def red11174 : Term Key := (.mul .one (.mul .one (.atom Dict.k249)))
def entry723 : Entry := ⟨Dict.k249,(.mul .one red11174),fun _ _ => by code_refl⟩
def red11178 : Term Key := (.mul .one (.mul .one (.atom Dict.k258)))
def entry724 : Entry := ⟨Dict.k258,(.mul .one red11178),fun _ _ => by code_refl⟩
def red11180 : Term Key := (.mul .one (.mul .one (.atom Dict.k5)))
def entry725 : Entry := ⟨(.moment .h (.field .U [])),(.mul .one red11180),fun _ _ => by code_refl⟩
def red11182 : Term Key := (.mul .one (.mul .one (.atom Dict.k28)))
def entry726 : Entry := ⟨(.moment .h (.raw [0,1,1,1,1])),(.mul (.mul (.arg (.rank .prev)) .one) red11182),fun _ _ => by code_refl⟩
def entry727 : Entry := ⟨(.moment .h (.raw [0,1,1,1])),(.mul (.mul (.arg (.rank .prev)) .one) red2644),fun _ _ => by code_refl⟩
def red11185 : Term Key := (.mul (.mul (.arg (.rank .prev)) .one) red2658)
def entry728 : Entry := ⟨(.moment .h (.raw [0,1,1,2])),red11185,fun _ _ => by code_refl⟩
def entry729 : Entry := ⟨(.moment .h (.raw [0,1,1,3])),(.mul (.mul (.arg (.rank .prev)) .one) red2672),fun _ _ => by code_refl⟩
def entry730 : Entry := ⟨(.moment .h (.raw [0,1,1])),(.mul (.mul (.arg (.rank .prev)) .one) red2605),fun _ _ => by code_refl⟩
def red11188 : Term Key := (.mul (.mul (.arg (.rank .prev)) .one) red2248)
def entry731 : Entry := ⟨(.moment .h (.raw [0,1,2])),red11188,fun _ _ => by code_refl⟩
def entry732 : Entry := ⟨(.moment .h (.raw [0,1,3])),(.mul (.mul (.arg (.rank .prev)) .one) red2627),fun _ _ => by code_refl⟩
def entry733 : Entry := ⟨(.moment .h (.raw [0,1])),(.mul (.mul (.arg (.rank .prev)) .one) red2562),fun _ _ => by code_refl⟩
def entry734 : Entry := ⟨(.moment .h (.raw [0,2,1,1])),red11185,fun _ _ => by code_refl⟩
def entry735 : Entry := ⟨(.moment .h (.raw [0,2,1])),red11188,fun _ _ => by code_refl⟩
def entry736 : Entry := ⟨(.moment .h (.raw [0,2,2])),(.mul (.mul (.arg (.rank .prev)) .one) red2265),fun _ _ => by code_refl⟩
def entry737 : Entry := ⟨(.moment .h (.raw [0,2,3])),(.mul (.mul (.arg (.rank .prev)) .one) red2282),fun _ _ => by code_refl⟩
def entry738 : Entry := ⟨(.moment .h (.raw [0,2])),(.mul (.mul (.arg (.rank .prev)) .one) red2245),fun _ _ => by code_refl⟩
def entry739 : Entry := ⟨(.moment .h (.raw [0,3])),(.mul (.mul (.arg (.rank .prev)) .one) red2589),fun _ _ => by code_refl⟩
def entry740 : Entry := ⟨(.moment .h (.raw [0])),(.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.mul .one red2310))),fun _ _ => by code_refl⟩
def red11198 : Term Key := (.mul .one (.mul .one (.atom Dict.k163)))
def entry741 : Entry := ⟨Dict.k163,(.mul .one red11198),fun _ _ => by code_refl⟩
def red11202 : Term Key := (.mul .one (.mul .one (.atom Dict.k147)))
def entry742 : Entry := ⟨Dict.k147,(.mul .one red11202),fun _ _ => by code_refl⟩
def red11206 : Term Key := (.mul .one (.mul .one (.atom Dict.k171)))
def entry743 : Entry := ⟨Dict.k171,(.mul .one red11206),fun _ _ => by code_refl⟩
def red11210 : Term Key := (.mul .one (.mul .one (.atom Dict.k133)))
def entry744 : Entry := ⟨Dict.k133,(.mul .one red11210),fun _ _ => by code_refl⟩
def red11214 : Term Key := (.mul .one (.mul .one (.atom Dict.k154)))
def entry745 : Entry := ⟨Dict.k154,(.mul .one red11214),fun _ _ => by code_refl⟩
def red11218 : Term Key := (.mul .one (.mul .one (.atom Dict.k170)))
def entry746 : Entry := ⟨Dict.k170,(.mul .one red11218),fun _ _ => by code_refl⟩
def red11222 : Term Key := (.mul .one (.mul .one (.atom Dict.k131)))
def entry747 : Entry := ⟨Dict.k131,(.mul .one red11222),fun _ _ => by code_refl⟩
def red11226 : Term Key := (.mul .one (.mul .one (.atom Dict.k176)))
def entry748 : Entry := ⟨Dict.k176,(.mul .one red11226),fun _ _ => by code_refl⟩
def red11230 : Term Key := (.mul .one (.mul .one (.atom Dict.k137)))
def entry749 : Entry := ⟨Dict.k137,(.mul .one red11230),fun _ _ => by code_refl⟩
def red11234 : Term Key := (.mul .one (.mul .one (.atom Dict.k153)))
def entry750 : Entry := ⟨Dict.k153,(.mul .one red11234),fun _ _ => by code_refl⟩
def red11238 : Term Key := (.mul .one (.mul .one (.atom Dict.k169)))
def entry751 : Entry := ⟨Dict.k169,(.mul .one red11238),fun _ _ => by code_refl⟩
def entry752 : Entry := ⟨Dict.k28,(.mul .one red11182),fun _ _ => by code_refl⟩
def red11243 : Term Key := (.mul .one (.mul .one (.atom Dict.k158)))
def entry753 : Entry := ⟨Dict.k158,(.mul .one red11243),fun _ _ => by code_refl⟩
def red11247 : Term Key := (.mul .one (.mul .one (.atom Dict.k175)))
def entry754 : Entry := ⟨Dict.k175,(.mul .one red11247),fun _ _ => by code_refl⟩

#print axioms entry754
end Erdos1020.Slice.Traces.Moments.Code
