import Erdos1020General.CodeRows03

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr2896 : Term Entry := (.div (.add expr2893 expr2894) (.nat 2))
def expr2900 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1061)) (.mul (.mul .one (.atom entry1358)) (.atom entry1061))) (.nat 2))
def baseBlocks544 : List (Term Entry) := [
  expr2807, expr2811,
  expr2815, expr2819,
  expr2823, expr2827,
  expr2831, expr2835,
  expr2841, expr2845,
  (.div (.add expr2846 expr2847) (.nat 2)), expr2853,
  expr2857, expr2861,
  (.div (.add expr2862 expr2863) (.nat 2)), expr2869,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1136)) (.mul (.mul .one (.atom entry416)) (.atom entry1136))) (.nat 2)), expr2877,
  (.div (.add expr2878 expr2879) (.nat 2)), (.div (.add expr2882 expr2882) (.nat 2)),
  (.div (.add expr2885 expr2886) (.nat 2)), expr2892,
  expr2896, expr2900]
def expr2901 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1088))
def expr2902 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1088))
def expr2905 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1124))
def expr2906 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1124))
def expr2908 : Term Entry := (.div (.add expr2905 expr2906) (.nat 2))
def expr2916 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1044)) (.mul (.mul .one (.atom entry1358)) (.atom entry1044))) (.nat 2))
def expr2917 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1030))
def expr2918 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1030))
def expr2921 : Term Entry := (.mul expr1941 (.atom entry1149))
def expr2922 : Term Entry := (.mul expr1943 (.atom entry1149))
def expr2925 : Term Entry := (.mul expr1947 (.atom entry1149))
def expr2928 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1056))
def expr2929 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1056))
def expr2931 : Term Entry := (.div (.add expr2928 expr2929) (.nat 2))
def expr2932 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1073))
def expr2946 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1037)) (.mul (.mul .one (.atom entry416)) (.atom entry1037))) (.nat 2))
def expr2947 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1023))
def expr2948 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1023))
def expr2951 : Term Entry := (.mul expr1899 (.atom entry1102))
def expr2954 : Term Entry := (.mul expr1943 (.atom entry1102))
def expr2955 : Term Entry := (.mul expr1941 (.atom entry1102))
def expr2958 : Term Entry := (.mul expr1899 (.atom entry1076))
def expr2960 : Term Entry := (.div (.add expr2958 expr2958) (.nat 2))
def expr2961 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1056))
def expr2962 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1056))
def expr2964 : Term Entry := (.div (.add expr2961 expr2962) (.nat 2))
def expr2965 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1073))
def baseBlocks568 : List (Term Entry) := [
  (.div (.add expr2901 expr2902) (.nat 2)), expr2908,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1136)) (.mul (.mul .one (.atom entry1358)) (.atom entry1136))) (.nat 2)), expr2916,
  (.div (.add expr2917 expr2918) (.nat 2)), (.div (.add expr2921 expr2922) (.nat 2)),
  (.div (.add expr2925 expr2925) (.nat 2)), expr2853,
  expr2857, expr2861,
  expr2931, (.div (.add expr2932 (.mul (.mul .one (.atom entry416)) (.atom entry1083))) (.nat 2)),
  (.div (.add expr2862 (.mul (.mul .one (.atom entry416)) (.atom entry1109))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1100)) (.mul (.mul .one (.atom entry416)) (.atom entry1131))) (.nat 2)),
  expr2946, (.div (.add expr2947 expr2948) (.nat 2)),
  (.div (.add expr2951 expr2951) (.nat 2)), (.div (.add expr2954 expr2955) (.nat 2)),
  expr2960, expr2892,
  expr2896, expr2900,
  expr2964, (.div (.add expr2965 (.mul (.mul .one (.atom entry1358)) (.atom entry1083))) (.nat 2))]
def expr2979 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1037)) (.mul (.mul .one (.atom entry1358)) (.atom entry1037))) (.nat 2))
def expr2980 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1023))
def expr2981 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1023))
def expr2986 : Term Entry := (.mul expr1947 (.atom entry1102))
def expr2989 : Term Entry := (.mul expr1941 (.atom entry1076))
def expr2990 : Term Entry := (.mul expr1943 (.atom entry1076))
def expr2992 : Term Entry := (.div (.add expr2989 expr2990) (.nat 2))
def expr2993 : Term Entry := (.mul expr1947 (.atom entry1076))
def expr2995 : Term Entry := (.div (.add expr2993 expr2993) (.nat 2))
def expr3022 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1041)) (.mul (.mul .one (.atom entry416)) (.atom entry1041))) (.nat 2))
def expr3023 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1027))
def expr3024 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1027))
def expr3027 : Term Entry := (.mul expr1899 (.atom entry1124))
def expr3030 : Term Entry := (.mul expr1943 (.atom entry1124))
def expr3031 : Term Entry := (.mul expr1941 (.atom entry1124))
def expr3042 : Term Entry := (.mul expr1899 (.atom entry1121))
def baseBlocks592 : List (Term Entry) := [
  (.div (.add expr2901 (.mul (.mul .one (.atom entry1358)) (.atom entry1109))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1100)) (.mul (.mul .one (.atom entry1358)) (.atom entry1131))) (.nat 2)),
  expr2979, (.div (.add expr2980 expr2981) (.nat 2)),
  (.div (.add expr2955 expr2954) (.nat 2)), (.div (.add expr2986 expr2986) (.nat 2)),
  expr2992, expr2995,
  expr2869, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1109)) expr2863) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1106)) (.mul (.mul .one (.atom entry416)) (.atom entry1073))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1104)) (.mul (.mul .one (.atom entry416)) (.atom entry1058))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1107)) (.mul (.mul .one (.atom entry416)) (.atom entry1085))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1121)) (.mul (.mul .one (.atom entry416)) (.atom entry1121))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1122)) (.mul (.mul .one (.atom entry416)) (.atom entry1133))) (.nat 2)), expr3022,
  (.div (.add expr3023 expr3024) (.nat 2)), (.div (.add expr3027 expr3027) (.nat 2)),
  (.div (.add expr3030 expr3031) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry1109)) (.mul expr1899 (.atom entry1088))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry1109)) (.mul expr1941 (.atom entry1088))) (.nat 2)), (.div (.add expr3042 expr3042) (.nat 2)),
  expr2908, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1109)) expr2902) (.nat 2))]
def expr3071 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1041)) (.mul (.mul .one (.atom entry1358)) (.atom entry1041))) (.nat 2))
def expr3072 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1027))
def expr3073 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1027))
def expr3078 : Term Entry := (.mul expr1947 (.atom entry1124))
def expr3093 : Term Entry := (.mul expr1947 (.atom entry1121))
def expr3096 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1051))
def expr3097 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1051))
def expr3114 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1034)) (.mul (.mul .one (.atom entry416)) (.atom entry1034))) (.nat 2))
def expr3115 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1020))
def expr3116 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1020))
def baseBlocks616 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1106)) (.mul (.mul .one (.atom entry1358)) (.atom entry1073))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1104)) (.mul (.mul .one (.atom entry1358)) (.atom entry1058))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1107)) (.mul (.mul .one (.atom entry1358)) (.atom entry1085))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1121)) (.mul (.mul .one (.atom entry1358)) (.atom entry1121))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1122)) (.mul (.mul .one (.atom entry1358)) (.atom entry1133))) (.nat 2)), expr3071,
  (.div (.add expr3072 expr3073) (.nat 2)), (.div (.add expr3031 expr3030) (.nat 2)),
  (.div (.add expr3078 expr3078) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry1109)) (.mul expr1943 (.atom entry1088))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry1109)) (.mul expr1947 (.atom entry1088))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry1121)) (.mul expr1943 (.atom entry1121))) (.nat 2)),
  (.div (.add expr3093 expr3093) (.nat 2)), expr2857,
  expr2861, expr2931,
  (.div (.add expr3096 expr3097) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1058)) (.mul (.mul .one (.atom entry416)) (.atom entry1080))) (.nat 2)),
  (.div (.add expr2932 (.mul (.mul .one (.atom entry416)) (.atom entry1106))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1074)) (.mul (.mul .one (.atom entry416)) (.atom entry1128))) (.nat 2)),
  expr3114, (.div (.add expr3115 expr3116) (.nat 2)),
  expr2960, (.div (.add expr2990 expr2989) (.nat 2))]
def expr3121 : Term Entry := (.mul expr1899 (.atom entry1061))
def expr3124 : Term Entry := (.mul expr1943 (.atom entry1061))
def expr3125 : Term Entry := (.mul expr1941 (.atom entry1061))
def expr3136 : Term Entry := (.mul expr1899 (.atom entry1056))
def expr3139 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1051))
def expr3140 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1051))
def expr3157 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1034)) (.mul (.mul .one (.atom entry1358)) (.atom entry1034))) (.nat 2))
def expr3158 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1020))
def expr3159 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1020))
def expr3164 : Term Entry := (.mul expr1947 (.atom entry1061))
def expr3179 : Term Entry := (.mul expr1947 (.atom entry1056))
def baseBlocks640 : List (Term Entry) := [
  (.div (.add expr3121 expr3121) (.nat 2)), (.div (.add expr3124 expr3125) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry1073)) (.mul expr1899 (.atom entry1106))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry1073)) (.mul expr1941 (.atom entry1106))) (.nat 2)),
  (.div (.add expr3136 expr3136) (.nat 2)), expr2896,
  expr2900, expr2964,
  (.div (.add expr3139 expr3140) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1058)) (.mul (.mul .one (.atom entry1358)) (.atom entry1080))) (.nat 2)),
  (.div (.add expr2965 (.mul (.mul .one (.atom entry1358)) (.atom entry1106))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1074)) (.mul (.mul .one (.atom entry1358)) (.atom entry1128))) (.nat 2)),
  expr3157, (.div (.add expr3158 expr3159) (.nat 2)),
  expr2992, expr2995,
  (.div (.add expr3125 expr3124) (.nat 2)), (.div (.add expr3164 expr3164) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1073)) (.mul expr1943 (.atom entry1106))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry1073)) (.mul expr1947 (.atom entry1106))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1056)) (.mul expr1943 (.atom entry1056))) (.nat 2)), (.div (.add expr3179 expr3179) (.nat 2)),
  expr2693, expr2697]
def expr3183 : Term Entry := (.mul (.mul .one .one) (.atom entry1046))
def expr3185 : Term Entry := (.div (.add expr3183 expr3183) (.nat 2))
def expr3187 : Term Entry := (.mul (.mul .one .one) (.atom entry1049))
def expr3189 : Term Entry := (.mul (.mul .one .one) (.atom entry1077))
def expr3193 : Term Entry := (.mul (.mul .one .one) (.atom entry1103))
def expr3197 : Term Entry := (.mul (.mul .one .one) (.atom entry1054))
def expr3199 : Term Entry := (.mul (.mul .one .one) (.atom entry1125))
def expr3203 : Term Entry := (.mul (.mul .one .one) (.atom entry1031))
def expr3205 : Term Entry := (.div (.add expr3203 expr3203) (.nat 2))
def expr3207 : Term Entry := (.mul (.mul .one .one) (.atom entry1017))
def expr3209 : Term Entry := (.div (.add expr3207 expr3207) (.nat 2))
def expr3235 : Term Entry := (.mul (.mul .one .one) (.atom entry1045))
def expr3237 : Term Entry := (.div (.add expr3235 expr3235) (.nat 2))
def baseBlocks664 : List (Term Entry) := [
  expr2701, expr3185,
  (.div (.add expr3187 expr3189) (.nat 2)), (.div (.add expr2719 expr3193) (.nat 2)),
  (.div (.add expr3197 expr3199) (.nat 2)), expr3205,
  expr3209, (.div (.add expr2929 expr2928) (.nat 2)),
  (.div (.add expr2962 expr2961) (.nat 2)), (.div (.add expr3097 expr3096) (.nat 2)),
  (.div (.add expr3140 expr3139) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry1053)) (.mul (.mul (.atom entry416) .one) (.atom entry1103))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry1053)) (.mul (.mul (.atom entry1358) .one) (.atom entry1103))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry1048)) (.mul (.mul (.atom entry416) .one) (.atom entry1048))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry1048)) (.mul (.mul (.atom entry1358) .one) (.atom entry1048))) (.nat 2)), expr3237,
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1149)) (.mul (.mul .one (.atom entry1341)) (.atom entry1149))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1102)) (.mul (.mul .one (.atom entry1341)) (.atom entry1102))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1076)) (.mul (.mul .one (.atom entry1341)) (.atom entry1076))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1061)) (.mul (.mul .one (.atom entry1341)) (.atom entry1061))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1088)) (.mul (.mul .one (.atom entry1341)) (.atom entry1088))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1124)) (.mul (.mul .one (.atom entry1341)) (.atom entry1124))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1136)) (.mul (.mul .one (.atom entry1341)) (.atom entry1136))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1044)) (.mul (.mul .one (.atom entry1341)) (.atom entry1044))) (.nat 2))]
def expr3310 : Term Entry := (.mul expr2339 (.atom entry1149))
def baseBlocks688 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1030)) (.mul (.mul .one (.atom entry1341)) (.atom entry1030))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry1149)) (.mul expr2301 (.atom entry1149))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry1149)) (.mul expr2307 (.atom entry1149))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry1102)) (.mul expr2301 (.atom entry1102))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry1102)) (.mul expr2307 (.atom entry1102))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry1124)) (.mul expr2301 (.atom entry1124))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry1124)) (.mul expr2307 (.atom entry1124))) (.nat 2)), (.div (.add (.mul expr2299 (.atom entry1076)) (.mul expr2301 (.atom entry1076))) (.nat 2)),
  (.div (.add (.mul expr2305 (.atom entry1076)) (.mul expr2307 (.atom entry1076))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1056)) (.mul (.mul .one (.atom entry1341)) (.atom entry1056))) (.nat 2)),
  (.div (.add expr3310 expr3310) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1149)) (.mul (.mul .one (.atom entry1342)) (.atom entry1149))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1102)) (.mul (.mul .one (.atom entry1342)) (.atom entry1102))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1076)) (.mul (.mul .one (.atom entry1342)) (.atom entry1076))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1061)) (.mul (.mul .one (.atom entry1342)) (.atom entry1061))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1088)) (.mul (.mul .one (.atom entry1342)) (.atom entry1088))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1124)) (.mul (.mul .one (.atom entry1342)) (.atom entry1124))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1136)) (.mul (.mul .one (.atom entry1342)) (.atom entry1136))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1044)) (.mul (.mul .one (.atom entry1342)) (.atom entry1044))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1030)) (.mul (.mul .one (.atom entry1342)) (.atom entry1030))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry1149)) (.mul expr2383 (.atom entry1149))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry1149)) (.mul expr2389 (.atom entry1149))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry1102)) (.mul expr2383 (.atom entry1102))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry1102)) (.mul expr2389 (.atom entry1102))) (.nat 2))]
def expr3389 : Term Entry := (.mul expr2427 (.atom entry1149))
def baseBlocks712 : List (Term Entry) := [
  (.div (.add (.mul expr2381 (.atom entry1124)) (.mul expr2383 (.atom entry1124))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry1124)) (.mul expr2389 (.atom entry1124))) (.nat 2)),
  (.div (.add (.mul expr2381 (.atom entry1076)) (.mul expr2383 (.atom entry1076))) (.nat 2)), (.div (.add (.mul expr2387 (.atom entry1076)) (.mul expr2389 (.atom entry1076))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1056)) (.mul (.mul .one (.atom entry1342)) (.atom entry1056))) (.nat 2)), (.div (.add (.mul expr2421 (.atom entry1149)) (.mul expr2423 (.atom entry1149))) (.nat 2)),
  (.div (.add expr3389 expr3389) (.nat 2)), expr2681,
  expr2684, expr2687,
  expr2687, expr2690,
  expr2693, expr2690,
  expr2693, expr2697,
  expr2701, expr2693,
  expr2697, expr2701,
  expr3185, expr3237,
  (.div (.add expr2707 expr2707) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1068)) expr2713) (.nat 2))]
def expr3413 : Term Entry := (.mul (.mul .one .one) (.atom entry1064))
def expr3457 : Term Entry := (.mul (.mul .one .one) (.atom entry1094))
def baseBlocks736 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry1065)) expr2719) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1063)) expr3187) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1062)) (.mul (.mul .one .one) (.atom entry1047))) (.nat 2)), (.div (.add expr3413 expr3413) (.nat 2)),
  expr2704, expr2709,
  expr2715, expr2721,
  (.div (.add expr3189 expr3187) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1079)) (.mul (.mul .one .one) (.atom entry1066))) (.nat 2)),
  expr2725, (.div (.add expr2752 expr2752) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1095)) expr2756) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1092)) expr2762) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1090)) expr3197) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1089)) (.mul (.mul .one .one) (.atom entry1050))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1091)) (.mul (.mul .one .one) (.atom entry1067))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1093)) (.mul (.mul .one .one) (.atom entry1082))) (.nat 2)),
  (.div (.add expr3457 expr3457) (.nat 2)), expr2728,
  expr2731, expr2734,
  expr2738, (.div (.add expr3193 expr2719) (.nat 2))]
def expr3465 : Term Entry := (.mul (.mul .one .one) (.atom entry1070))
def expr3513 : Term Entry := (.mul (.mul .one .one) (.atom entry1118))
def expr3517 : Term Entry := (.mul (.mul .one .one) (.atom entry1117))
def baseBlocks760 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry1105)) expr3465) (.nat 2)), expr2744,
  (.div (.add (.mul (.mul .one .one) (.atom entry1108)) (.mul (.mul .one .one) (.atom entry1097))) (.nat 2)), expr2747,
  expr2747, (.div (.add (.mul (.mul .one .one) (.atom entry1116)) expr2742) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1113)) expr3465) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1111)) (.mul (.mul .one .one) (.atom entry1057))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1110)) (.mul (.mul .one .one) (.atom entry1052))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1112)) (.mul (.mul .one .one) (.atom entry1069))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1114)) (.mul (.mul .one .one) (.atom entry1084))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1115)) (.mul (.mul .one .one) (.atom entry1096))) (.nat 2)),
  (.div (.add expr3513 expr3513) (.nat 2)), (.div (.add expr3517 expr3517) (.nat 2)),
  expr2750, expr2754,
  expr2758, expr2764,
  (.div (.add expr3199 expr3197) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1127)) (.mul (.mul .one .one) (.atom entry1071))) (.nat 2)),
  expr2770, (.div (.add (.mul (.mul .one .one) (.atom entry1130)) (.mul (.mul .one .one) (.atom entry1098))) (.nat 2)),
  expr2774, (.div (.add (.mul (.mul .one .one) (.atom entry1132)) (.mul (.mul .one .one) (.atom entry1119))) (.nat 2))]
def expr3541 : Term Entry := (.mul (.mul .one .one) (.atom entry1148))
def expr3605 : Term Entry := (.mul (.mul .one .one) (.atom entry1147))
def expr3609 : Term Entry := (.mul (.mul .one .one) (.atom entry1033))
def expr3613 : Term Entry := (.mul (.mul .one .one) (.atom entry1036))
def expr3617 : Term Entry := (.mul (.mul .one .one) (.atom entry1040))
def expr3619 : Term Entry := (.div (.add expr3617 expr3617) (.nat 2))

#print axioms expr3619
end Erdos1020.Slice.Traces.Moments.Code
