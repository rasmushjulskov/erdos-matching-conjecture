import Erdos1020General.CodeLookup03

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red2512 : Term Key := (.add (.mul (.arg (.prob .all .here 1)) red2506) .zero)
def red2514 : Term Key := (.mul .one (.add red2510 red2512))
def entry445 : Entry := ⟨(.first 2 2),(.sub red2514 (.mul (.mul .one red2224) (.mul .one red2224))),fun _ _ => by code_refl⟩
def red2528 : Term Key := (.sub (.arg (.name .B)) (.arg (.name .b)))
def red2530 : Term Key := (.add (.sub .one (.arg (.name .B))) (.mul red2528 (.sub .one (.atom Dict.k0))))
def red2532 : Term Key := (.mul red2530 (.arg (.name .fac)))
def red2527 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k3))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k3))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one red2310)) (.mul .one (.atom Dict.k3))) (.arg (.name .m)))) .zero))
def red2538 : Term Key := (.div (.sub (.add (.mul red2532 .zero) (.mul (.arg (.name .b)) (.atom Dict.k1))) (.mul (.arg (.name .B)) red2527)) (.sub .one (.arg (.name .B))))
def red2543 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one red2538)) (.mul (.arg (.name .B)) (.mul .one red2527)))
def red2546 : Term Key := (.mul .one (.add (.sub .one (.arg (.name .b))) (.mul (.arg (.name .b)) (.atom Dict.k0))))
def red2553 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one red2310)) (.mul (.mul (.arg (.rank .prev)) .one) red2310)) (.arg (.name .m)))) .zero)
def red2557 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one red2546)) (.mul (.arg (.name .B)) (.mul .one red2553)))
def entry446 : Entry := ⟨(.first 3 3),(.mul (.arg (.name .b)) (.sub red2543 (.mul red2557 (.mul .one red2212)))),fun _ _ => by code_refl⟩
def red2562 : Term Key := (.mul .one (.mul .one (.atom Dict.k3)))
def red2575 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2562) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k3)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.mul .one red2310))) red2562) (.arg (.name .m)))) .zero)) (.mul (.mul .one (.mul .one red2310)) (.mul .one red2212)))
def entry447 : Entry := ⟨(.first 4 0),red2575,fun _ _ => by code_refl⟩
def red2588 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2245) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k20)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.mul .one red2310))) red2245) (.arg (.name .m)))) .zero)) (.mul (.mul .one (.mul .one red2310)) (.mul .one red2208)))
def entry448 : Entry := ⟨(.first 4 1),red2588,fun _ _ => by code_refl⟩
def red2589 : Term Key := (.mul .one (.mul .one (.atom Dict.k21)))
def red2602 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2589) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k21)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.mul .one red2310))) red2589) (.arg (.name .m)))) .zero)) (.mul (.mul .one (.mul .one red2310)) (.mul .one red2224)))
def entry449 : Entry := ⟨(.first 4 2),red2602,fun _ _ => by code_refl⟩
def entry450 : Entry := ⟨(.first 4 3),(.mul (.arg (.name .b)) red2575),fun _ _ => by code_refl⟩
def entry451 : Entry := ⟨(.first 4 4),(.atom Dict.k2),fun _ _ => by code_refl⟩
def red2605 : Term Key := (.mul .one (.mul .one (.atom Dict.k22)))
def red2618 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2605) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k22)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) red2562) red2605) (.arg (.name .m)))) .zero)) (.mul red2562 (.mul .one red2212)))
def entry452 : Entry := ⟨(.first 5 0),red2618,fun _ _ => by code_refl⟩
def entry453 : Entry := ⟨(.first 5 1),(.sub (.add red2254 (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) red2562) red2248) (.arg (.name .m)))) .zero)) (.mul red2562 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2627 : Term Key := (.mul .one (.mul .one (.atom Dict.k24)))
def entry454 : Entry := ⟨(.first 5 2),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2627) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k24)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) red2562) red2627) (.arg (.name .m)))) .zero)) (.mul red2562 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry455 : Entry := ⟨(.first 5 3),(.mul (.arg (.name .b)) red2618),fun _ _ => by code_refl⟩
def entry456 : Entry := ⟨Dict.k46,(.atom Dict.k46),fun _ _ => by code_refl⟩
def entry457 : Entry := ⟨Dict.k47,(.atom Dict.k47),fun _ _ => by code_refl⟩
def red2644 : Term Key := (.mul .one (.mul .one (.atom Dict.k25)))
def red2657 : Term Key := (.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2644) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k25)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) red2605) red2644) (.arg (.name .m)))) .zero)) (.mul red2605 (.mul .one red2212)))
def entry458 : Entry := ⟨(.first 6 0),red2657,fun _ _ => by code_refl⟩
def red2658 : Term Key := (.mul .one (.mul .one (.atom Dict.k26)))
def entry459 : Entry := ⟨(.first 6 1),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2658) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k26)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) red2605) red2658) (.arg (.name .m)))) .zero)) (.mul red2605 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2672 : Term Key := (.mul .one (.mul .one (.atom Dict.k27)))
def entry460 : Entry := ⟨(.first 6 2),(.sub (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 red2672) (.mul (.mul (.arg (.rank .prev)) .one) (.mul .one (.atom Dict.k27)))) (.arg (.name .m)))) (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) red2605) red2672) (.arg (.name .m)))) .zero)) (.mul red2605 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry461 : Entry := ⟨(.first 6 3),(.mul (.arg (.name .b)) red2657),fun _ _ => by code_refl⟩
def entry462 : Entry := ⟨Dict.k48,(.atom Dict.k48),fun _ _ => by code_refl⟩
def entry463 : Entry := ⟨Dict.k49,(.atom Dict.k49),fun _ _ => by code_refl⟩
def entry464 : Entry := ⟨Dict.k50,(.atom Dict.k50),fun _ _ => by code_refl⟩
def red2691 : Term Key := (.sub red2374 (.mul red2543 (.mul .one red2212)))
def entry465 : Entry := ⟨(.first 7 0),red2691,fun _ _ => by code_refl⟩
def red2694 : Term Key := (.mul .one (.mul .one (.atom Dict.k30)))
def red2699 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k23))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k23))) (.arg (.name .m))))
def red2703 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k23))) (.arg (.name .m))))
def red2706 : Term Key := (.add red2699 (.add red2332 (.add red2703 red2337)))
def red2710 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2694) (.mul (.arg (.name .B)) (.mul .one red2706)))
def entry466 : Entry := ⟨(.first 7 1),(.sub red2710 (.mul red2543 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2715 : Term Key := (.mul .one (.mul .one (.atom Dict.k31)))
def red2720 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k24))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k24))) (.arg (.name .m))))
def red2724 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k21))) (.mul .one (.atom Dict.k24))) (.arg (.name .m))))
def red2727 : Term Key := (.add red2720 (.add red2402 (.add red2724 red2411)))
def red2731 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2715) (.mul (.arg (.name .B)) (.mul .one red2727)))
def entry467 : Entry := ⟨(.first 7 2),(.sub red2731 (.mul red2543 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry468 : Entry := ⟨(.first 7 3),(.mul (.arg (.name .b)) red2691),fun _ _ => by code_refl⟩
def entry469 : Entry := ⟨Dict.k51,(.atom Dict.k51),fun _ _ => by code_refl⟩
def entry470 : Entry := ⟨Dict.k52,(.atom Dict.k52),fun _ _ => by code_refl⟩
def entry471 : Entry := ⟨Dict.k53,(.atom Dict.k53),fun _ _ => by code_refl⟩
def entry472 : Entry := ⟨Dict.k54,(.atom Dict.k54),fun _ _ => by code_refl⟩
def red2744 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k20))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k20))) (.arg (.name .m)))) red2367)
def red2750 : Term Key := (.div (.sub (.add (.mul red2532 (.atom Dict.k1)) (.mul (.arg (.name .b)) (.atom Dict.k16))) (.mul (.arg (.name .B)) red2744)) (.sub .one (.arg (.name .B))))
def red2755 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one red2750)) (.mul (.arg (.name .B)) (.mul .one red2744)))
def red2757 : Term Key := (.sub red2710 (.mul red2755 (.mul .one red2212)))
def entry473 : Entry := ⟨(.first 8 0),red2757,fun _ _ => by code_refl⟩
def red2760 : Term Key := (.mul .one (.mul .one (.atom Dict.k33)))
def red2767 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k34))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k34))) (.arg (.name .m)))) (.add red2406 (.add red2406 red2411)))
def entry474 : Entry := ⟨(.first 8 1),(.sub (.add (.mul (.sub .one (.arg (.name .B))) red2760) (.mul (.arg (.name .B)) (.mul .one red2767))) (.mul red2755 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2776 : Term Key := (.mul .one (.mul .one (.atom Dict.k35)))
def red2785 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k20))) (.mul .one (.atom Dict.k36))) (.arg (.name .m))))
def red2788 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k36))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k36))) (.arg (.name .m)))) (.add red2785 red2464)))
def red2791 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red2776) (.mul (.arg (.name .B)) red2788))
def entry475 : Entry := ⟨(.first 8 2),(.sub red2791 (.mul red2755 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry476 : Entry := ⟨(.first 8 3),(.mul (.arg (.name .b)) red2757),fun _ _ => by code_refl⟩
def entry477 : Entry := ⟨Dict.k55,(.atom Dict.k55),fun _ _ => by code_refl⟩
def entry478 : Entry := ⟨Dict.k56,(.atom Dict.k56),fun _ _ => by code_refl⟩
def entry479 : Entry := ⟨Dict.k57,(.atom Dict.k57),fun _ _ => by code_refl⟩
def entry480 : Entry := ⟨Dict.k58,(.atom Dict.k58),fun _ _ => by code_refl⟩
def entry481 : Entry := ⟨Dict.k59,(.atom Dict.k59),fun _ _ => by code_refl⟩
def red2805 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k21))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k21))) (.arg (.name .m)))) red2337)
def red2811 : Term Key := (.div (.sub (.add (.mul red2532 (.atom Dict.k16)) (.mul (.arg (.name .b)) (.atom Dict.k17))) (.mul (.arg (.name .B)) red2805)) (.sub .one (.arg (.name .B))))
def red2816 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) (.mul .one red2811)) (.mul (.arg (.name .B)) (.mul .one red2805)))
def red2818 : Term Key := (.sub red2731 (.mul red2816 (.mul .one red2212)))
def entry482 : Entry := ⟨(.first 9 0),red2818,fun _ _ => by code_refl⟩
def entry483 : Entry := ⟨(.first 9 1),(.sub red2791 (.mul red2816 (.mul .one red2208))),fun _ _ => by code_refl⟩
def red2823 : Term Key := (.mul .one (.mul .one (.atom Dict.k38)))
def red2836 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k21))) (.mul .one (.atom Dict.k39))) (.arg (.name .m))))
def red2841 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k19) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k40))) (.arg (.name .m)))) .zero)
def red2845 : Term Key := (.mul .one (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k39))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k39))) (.arg (.name .m)))) (.add red2836 (.add red2836 red2841))))
def entry484 : Entry := ⟨(.first 9 2),(.sub (.add (.mul (.sub .one (.arg (.name .B))) red2823) (.mul (.arg (.name .B)) red2845)) (.mul red2816 (.mul .one red2224))),fun _ _ => by code_refl⟩
def entry485 : Entry := ⟨(.first 9 3),(.mul (.arg (.name .b)) red2818),fun _ _ => by code_refl⟩
def entry486 : Entry := ⟨Dict.k60,(.atom Dict.k60),fun _ _ => by code_refl⟩
def entry487 : Entry := ⟨Dict.k61,(.atom Dict.k61),fun _ _ => by code_refl⟩
def entry488 : Entry := ⟨Dict.k62,(.atom Dict.k62),fun _ _ => by code_refl⟩
def entry489 : Entry := ⟨Dict.k63,(.atom Dict.k63),fun _ _ => by code_refl⟩
def entry490 : Entry := ⟨Dict.k64,(.atom Dict.k64),fun _ _ => by code_refl⟩
def entry491 : Entry := ⟨Dict.k65,(.atom Dict.k65),fun _ _ => by code_refl⟩
def entry492 : Entry := ⟨Dict.k2,(.atom Dict.k2),fun _ _ => by code_refl⟩
def red2918 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2553) red2527) .zero)
def red2933 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2527) red2370) .zero)
def red2882 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2553) red2744) .zero)
def red2954 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2918) red2933) (.add red2882 .zero))
def red2968 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2370) red2344) .zero)
def red2890 : Term Key := (.add red2699 (.add red2703 (.add red2332 red2337)))
def red2893 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2527) red2890) .zero)
def red2972 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2933) red2968) (.add red2893 .zero))
def red2927 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2744) red2706) .zero)
def red2869 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red2553) red2805) .zero)
def red2930 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2918) red2927) (.add red2869 .zero))
def red2897 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2882) red2893) (.add red2869 .zero))
def red2977 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2954) red2972) (.add red2930 (.add red2897 .zero)))
def red2988 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k25))) (.mul .one (.atom Dict.k28))) (.arg (.name .m))))
def red2899 : Term Key := (.add red2394 (.add red2402 (.add red2402 red2411)))
def red3000 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k28))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k28))) (.arg (.name .m)))) (.add red2988 (.add red2988 (.add red2394 (.add red2988 (.add red2394 (.add red2394 (.add red2402 (.add red2988 (.add red2394 (.add red2394 (.add red2402 red2899))))))))))))
def red2903 : Term Key := (.add red2390 (.add red2398 (.add red2398 (.add red2406 red2899))))
def red2906 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2370) red2903) .zero)
def red2939 : Term Key := (.add red2390 (.add red2398 (.add red2394 (.add red2402 (.add red2398 (.add red2406 (.add red2402 red2411)))))))
def red2872 : Term Key := (.add red2720 (.add red2724 (.add red2402 red2411)))
def red2875 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red2527) red2872) .zero)
def red2945 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2933) (.sub (.sub (.mul (.div .zero red272) red2890) red2939) .zero)) (.add red2875 .zero))
def red2910 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2893) red2906) (.add red2875 .zero))
def red2885 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2744) red2767) .zero)
def red2863 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul red2250 (.mul .one (.atom Dict.k32))) (.mul (.mul (.arg (.rank .prev)) .one) (.atom Dict.k32))) (.arg (.name .m)))) red2411)
def red2866 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k17) red272) red2553) red2863) .zero)
def red2924 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red2918) (.sub (.sub (.mul (.div .zero red272) red2805) red2727) .zero)) (.add red2866 .zero))
def red2879 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2869) red2875) (.add red2866 .zero))
def red2965 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2954) (.sub (.sub (.mul (.div .zero red272) red2927) (.sub (.sub (.mul (.div .zero red272) red2706) red2418) .zero)) (.add red2885 .zero))) (.add red2924 (.add red2879 .zero)))
def red2888 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2882) red2885) (.add red2866 .zero))
def red2950 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2930) red2945) (.add red2924 (.add red2888 .zero)))
def red2915 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2897) red2910) (.add red2888 (.add red2879 .zero)))
def red3023 : Term Key := (.mul (.arg (.prob .off .here 3)) red2950)
def red3024 : Term Key := (.mul (.arg (.prob .off .here 3)) red2915)
def red3027 : Term Key := (.mul (.arg (.prob .off .here 2)) red2888)
def red3028 : Term Key := (.mul (.arg (.prob .off .here 2)) red2879)
def red3031 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red2866) .zero)
def red3035 : Term Key := (.add red3024 (.add red3027 (.add red3028 (.add red3028 red3031))))
def red3045 : Term Key := (.add (.mul (.arg (.prob .off .here 4)) (.sub (.sub (.mul (.div .zero red272) red2977) (.sub (.sub (.mul (.div .zero red272) red2972) (.sub (.sub (.mul (.div .zero red272) red2968) (.sub (.sub (.mul (.div .zero red272) red2344) red3000) .zero)) (.add red2906 .zero))) (.add red2945 (.add red2910 .zero)))) (.add red2965 (.add red2950 (.add red2915 .zero))))) (.add (.mul (.arg (.prob .off .here 3)) red2965) (.add red3023 (.add red3024 (.add red3023 (.add (.mul (.arg (.prob .off .here 2)) red2924) (.add red3027 (.add red3024 (.add red3027 (.add red3028 red3035))))))))))
def red3048 : Term Key := (.add (.mul (.arg (.prob .all .here 0)) .one) .zero)
def red3109 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3048) red2212) .zero)
def red3124 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2212) red2209) .zero)
def red3068 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3048) red2208) .zero)
def red3147 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3109) red3124) (.add red3068 .zero))
def red3076 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2200) (.add red2218 .zero))
def red3169 : Term Key := (.sub (.mul (.div .zero red272) red2203) (.add red3076 (.add red2221 .zero)))
def red3077 : Term Key := (.mul (.arg (.prob .all .here 2)) red3076)
def red3173 : Term Key := (.add (.mul (.arg (.prob .all .here 3)) red3169) (.add red3077 (.add red2222 (.add red2222 red2224))))
def red3176 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2209) red3173) .zero)
def red3081 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2212) (.add red3077 red2224)) .zero)
def red3180 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3124) red3176) (.add red3081 .zero))
def red3118 : Term Key := (.sub (.sub (.mul (.div .zero red272) red2208) (.add red2222 red2224)) .zero)
def red3054 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red3048) red2224) .zero)
def red3121 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3109) red3118) (.add red3054 .zero))
def red3085 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3068) red3081) (.add red3054 .zero))
def red3185 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3147) red3180) (.add red3121 (.add red3085 .zero)))
def red3056 : Term Key := (.sub (.mul (.div (.atom Dict.k16) red272) red2200) (.add red2232 .zero))
def red3089 : Term Key := (.sub (.mul (.div (.atom Dict.k1) red272) red2203) (.add red3056 (.add red2485 .zero)))
def red3128 : Term Key := (.sub (.mul (.div .zero red272) red3076) (.add red3056 (.add red2235 .zero)))
def red3150 : Term Key := (.sub (.mul (.div .zero red272) red2221) (.add red2235 (.add red2485 .zero)))
def red3190 : Term Key := (.sub (.mul (.div .zero red272) red3169) (.add red3089 (.add red3128 (.add red3150 .zero))))
def red3091 : Term Key := (.mul (.arg (.prob .all .here 3)) red3089)
def red3129 : Term Key := (.mul (.arg (.prob .all .here 3)) red3128)
def red3151 : Term Key := (.mul (.arg (.prob .all .here 3)) red3150)
def red3057 : Term Key := (.mul (.arg (.prob .all .here 2)) red3056)
def red3154 : Term Key := (.add red3151 (.add red2236 (.add red2486 (.add red2486 red2238))))
def red3202 : Term Key := (.add (.mul (.arg (.prob .all .here 4)) red3190) (.add red3091 (.add red3129 (.add red3151 (.add red3129 (.add red3057 (.add red2236 (.add red3151 (.add red2236 (.add red2486 red3154))))))))))
def red3097 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2209) (.add red3091 (.add red3057 (.add red2486 (.add red2236 red2238))))) .zero)
def red3061 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red2212) (.add red3057 red2238)) .zero)
def red3138 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3124) (.sub (.sub (.mul (.div .zero red272) (.add red3077 red2224)) (.add red3129 (.add red3057 (.add red2236 (.add red2486 red2238))))) .zero)) (.add red3061 .zero))
def red3101 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3081) red3097) (.add red3061 .zero))
def red3071 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red2208) (.add red2236 red2238)) .zero)
def red3051 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k17) red272) red3048) red2238) .zero)
def red3115 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k16) red272) red3109) (.sub (.sub (.mul (.div .zero red272) red2224) (.add red2486 red2238)) .zero)) (.add red3051 .zero))
def red3065 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3054) red3061) (.add red3051 .zero))
def red3165 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3147) (.sub (.sub (.mul (.div .zero red272) red3118) (.sub (.sub (.mul (.div .zero red272) (.add red2222 red2224)) red3154) .zero)) (.add red3071 .zero))) (.add red3115 (.add red3065 .zero)))
def red3074 : Term Key := (.sub (.sub (.mul (.div (.atom Dict.k1) red272) red3068) red3071) (.add red3051 .zero))
def red3143 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3121) red3138) (.add red3115 (.add red3074 .zero)))
def red3106 : Term Key := (.sub (.sub (.mul (.div .zero red272) red3085) red3101) (.add red3074 (.add red3065 .zero)))
def red3223 : Term Key := (.mul (.arg (.prob .off .here 3)) red3143)
def red3224 : Term Key := (.mul (.arg (.prob .off .here 3)) red3106)
def red3226 : Term Key := (.mul (.arg (.prob .off .here 2)) red3074)
def red3227 : Term Key := (.mul (.arg (.prob .off .here 2)) red3065)
def red3229 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3051) .zero)
def red3233 : Term Key := (.add red3224 (.add red3226 (.add red3227 (.add red3227 red3229))))
def red3243 : Term Key := (.add (.mul (.arg (.prob .off .here 4)) (.sub (.sub (.mul (.div .zero red272) red3185) (.sub (.sub (.mul (.div .zero red272) red3180) (.sub (.sub (.mul (.div .zero red272) red3176) (.sub (.sub (.mul (.div .zero red272) red3173) red3202) .zero)) (.add red3097 .zero))) (.add red3138 (.add red3101 .zero)))) (.add red3165 (.add red3143 (.add red3106 .zero))))) (.add (.mul (.arg (.prob .off .here 3)) red3165) (.add red3223 (.add red3224 (.add red3223 (.add (.mul (.arg (.prob .off .here 2)) red3115) (.add red3226 (.add red3224 (.add red3226 (.add red3227 red3233))))))))))
def red3248 : Term Key := (.neg (.div (.sub red3045 (.mul red3243 red2310)) (.arg (.name .rho))))
def red3252 : Term Key := (.mul .one (.mul .one (.atom Dict.k212)))
def entry493 : Entry := ⟨(.moment .d (.field .J [1,1,1,1])),(.mul .one (.sub (.mul .one red3248) red3252)),fun _ _ => by code_refl⟩
def red3257 : Term Key := (.mul (.arg (.prob .off .here 2)) red2897)
def red3259 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red2869) .zero)
def red3266 : Term Key := (.mul (.arg (.prob .off .here 2)) red3085)
def red3268 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3054) .zero)
def red3272 : Term Key := (.add (.mul (.arg (.prob .off .here 3)) red3185) (.add (.mul (.arg (.prob .off .here 2)) red3121) (.add red3266 (.add red3266 red3268))))
def red3276 : Term Key := (.neg (.div (.sub (.add (.mul (.arg (.prob .off .here 3)) red2977) (.add (.mul (.arg (.prob .off .here 2)) red2930) (.add red3257 (.add red3257 red3259)))) (.mul red3272 red2310)) (.arg (.name .rho))))
def red3280 : Term Key := (.mul .one (.mul .one (.atom Dict.k206)))
def entry494 : Entry := ⟨(.moment .d (.field .J [1,1,1])),(.mul .one (.sub (.mul .one red3276) red3280)),fun _ _ => by code_refl⟩
def red3286 : Term Key := (.neg (.div (.sub red3035 (.mul red3233 red2310)) (.arg (.name .rho))))
def red3290 : Term Key := (.mul .one (.mul .one (.atom Dict.k243)))
def entry495 : Entry := ⟨(.moment .d (.field .J [1,1,2])),(.mul .one (.sub (.mul .one red3286) red3290)),fun _ _ => by code_refl⟩
def red3295 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red2882) .zero)
def red3299 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3068) .zero)
def red3300 : Term Key := (.add (.mul (.arg (.prob .off .here 2)) red3147) red3299)
def red3304 : Term Key := (.neg (.div (.sub (.add (.mul (.arg (.prob .off .here 2)) red2954) red3295) (.mul red3300 red2310)) (.arg (.name .rho))))
def red3308 : Term Key := (.mul .one (.mul .one (.atom Dict.k122)))
def entry496 : Entry := ⟨(.moment .d (.field .J [1,1])),(.mul .one (.sub (.mul .one red3304) red3308)),fun _ _ => by code_refl⟩
def red3314 : Term Key := (.neg (.div (.sub (.add red3257 red3259) (.mul (.add red3266 red3268) red2310)) (.arg (.name .rho))))
def red3318 : Term Key := (.mul .one (.mul .one (.atom Dict.k207)))
def entry497 : Entry := ⟨(.moment .d (.field .J [1,2])),(.mul .one (.sub (.mul .one red3314) red3318)),fun _ _ => by code_refl⟩
def red3324 : Term Key := (.neg (.div (.sub (.add red3028 red3031) (.mul (.add red3227 red3229) red2310)) (.arg (.name .rho))))
def red3328 : Term Key := (.mul .one (.mul .one (.atom Dict.k244)))
def entry498 : Entry := ⟨(.moment .d (.field .J [1,3])),(.mul .one (.sub (.mul .one red3324) red3328)),fun _ _ => by code_refl⟩
def red3334 : Term Key := (.add (.mul (.arg (.prob .off .here 1)) red3109) .zero)
def red3338 : Term Key := (.neg (.div (.sub (.add (.mul (.arg (.prob .off .here 1)) red2918) .zero) (.mul red3334 red2310)) (.arg (.name .rho))))
def red3342 : Term Key := (.mul .one (.mul .one (.atom Dict.k90)))
def entry499 : Entry := ⟨(.moment .d (.field .J [1])),(.mul .one (.sub (.mul .one red3338) red3342)),fun _ _ => by code_refl⟩
def red3350 : Term Key := (.neg (.div (.sub (.add red3027 red3031) (.mul (.add red3226 red3229) red2310)) (.arg (.name .rho))))
def red3354 : Term Key := (.mul .one (.mul .one (.atom Dict.k245)))
def entry500 : Entry := ⟨(.moment .d (.field .J [2,2])),(.mul .one (.sub (.mul .one red3350) red3354)),fun _ _ => by code_refl⟩
def red3360 : Term Key := (.neg (.div (.sub red3295 (.mul red3299 red2310)) (.arg (.name .rho))))
def red3364 : Term Key := (.mul .one (.mul .one (.atom Dict.k97)))
def entry501 : Entry := ⟨(.moment .d (.field .J [2])),(.mul .one (.sub (.mul .one red3360) red3364)),fun _ _ => by code_refl⟩
def red3370 : Term Key := (.neg (.div (.sub red3259 (.mul red3268 red2310)) (.arg (.name .rho))))
def red3374 : Term Key := (.mul .one (.mul .one (.atom Dict.k105)))
def entry502 : Entry := ⟨(.moment .d (.field .J [3])),(.mul .one (.sub (.mul .one red3370) red3374)),fun _ _ => by code_refl⟩

#print axioms entry502
end Erdos1020.Slice.Traces.Moments.Code
