import Erdos1020General.CodeRows02

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr2339 : Term Entry := (.mul (.atom entry1341) (.atom entry1341))
def expr2340 : Term Entry := (.mul expr2339 (.atom entry1286))
def expr2381 : Term Entry := (.mul (.atom entry1342) (.atom entry416))
def expr2383 : Term Entry := (.mul (.atom entry416) (.atom entry1342))
def expr2387 : Term Entry := (.mul (.atom entry1342) (.atom entry1358))
def expr2389 : Term Entry := (.mul (.atom entry1358) (.atom entry1342))
def baseBlocks376 : List (Term Entry) := [
  (.div (.add (.mul expr2299 (.atom entry1239)) (.mul expr2301 (.atom entry1239))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1239)) (.mul expr2307 (.atom entry1239))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry1261)) (.mul expr2301 (.atom entry1261))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1261)) (.mul expr2307 (.atom entry1261))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry1213)) (.mul expr2301 (.atom entry1213))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1213)) (.mul expr2307 (.atom entry1213))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1193)) (.mul (.mul .one (.atom entry1341)) (.atom entry1193))) (.nat 2)), (.div (.add expr2340 expr2340) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1286)) (.mul (.mul .one (.atom entry1342)) (.atom entry1286))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1239)) (.mul (.mul .one (.atom entry1342)) (.atom entry1239))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1213)) (.mul (.mul .one (.atom entry1342)) (.atom entry1213))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1198)) (.mul (.mul .one (.atom entry1342)) (.atom entry1198))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1225)) (.mul (.mul .one (.atom entry1342)) (.atom entry1225))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1261)) (.mul (.mul .one (.atom entry1342)) (.atom entry1261))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1273)) (.mul (.mul .one (.atom entry1342)) (.atom entry1273))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1181)) (.mul (.mul .one (.atom entry1342)) (.atom entry1181))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1167)) (.mul (.mul .one (.atom entry1342)) (.atom entry1167))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1286)) (.mul expr2383 (.atom entry1286))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry1286)) (.mul expr2389 (.atom entry1286))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1239)) (.mul expr2383 (.atom entry1239))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry1239)) (.mul expr2389 (.atom entry1239))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1261)) (.mul expr2383 (.atom entry1261))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry1261)) (.mul expr2389 (.atom entry1261))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1213)) (.mul expr2383 (.atom entry1213))) (.nat 2))]
def expr2421 : Term Entry := (.mul (.atom entry1342) (.atom entry1341))
def expr2423 : Term Entry := (.mul (.atom entry1341) (.atom entry1342))
def expr2427 : Term Entry := (.mul (.atom entry1342) (.atom entry1342))
def expr2428 : Term Entry := (.mul expr2427 (.atom entry1286))
def baseBlocks400 : List (Term Entry) := [
  (.div (.add (.mul expr2387 (.atom entry1213)) (.mul expr2389 (.atom entry1213))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1193)) (.mul (.mul .one (.atom entry1342)) (.atom entry1193))) (.nat 2)),
  (.div (.add (.mul expr2421 (.atom entry1286)) (.mul expr2423 (.atom entry1286))) (.nat 2)), (.div (.add expr2428 expr2428) (.nat 2)),
  expr1703, expr1706,
  expr1709, expr1709,
  expr1712, expr1715,
  expr1712, expr1715,
  expr1719, expr1723,
  expr1715, expr1719,
  expr1723, expr2208,
  expr2260, (.div (.add expr1729 expr1729) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1205)) expr1735) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1202)) expr1741) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1200)) expr2210) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1199)) (.mul (.mul .one .one) (.atom entry1184))) (.nat 2))]
def expr2452 : Term Entry := (.mul (.mul .one .one) (.atom entry1201))
def expr2496 : Term Entry := (.mul (.mul .one .one) (.atom entry1231))
def expr2504 : Term Entry := (.mul (.mul .one .one) (.atom entry1207))
def baseBlocks424 : List (Term Entry) := [
  (.div (.add expr2452 expr2452) (.nat 2)), expr1726,
  expr1731, expr1737,
  expr1743, (.div (.add expr2212 expr2210) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1216)) (.mul (.mul .one .one) (.atom entry1203))) (.nat 2)), expr1747,
  (.div (.add expr1774 expr1774) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1232)) expr1778) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1229)) expr1784) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1227)) expr2220) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1226)) (.mul (.mul .one .one) (.atom entry1187))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1228)) (.mul (.mul .one .one) (.atom entry1204))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1230)) (.mul (.mul .one .one) (.atom entry1219))) (.nat 2)), (.div (.add expr2496 expr2496) (.nat 2)),
  expr1750, expr1753,
  expr1756, expr1760,
  (.div (.add expr2216 expr1741) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1242)) expr2504) (.nat 2)),
  expr1766, (.div (.add (.mul (.mul .one .one) (.atom entry1245)) (.mul (.mul .one .one) (.atom entry1234))) (.nat 2))]
def expr2552 : Term Entry := (.mul (.mul .one .one) (.atom entry1255))
def expr2556 : Term Entry := (.mul (.mul .one .one) (.atom entry1254))
def expr2580 : Term Entry := (.mul (.mul .one .one) (.atom entry1285))
def baseBlocks448 : List (Term Entry) := [
  expr1769, expr1769,
  (.div (.add (.mul (.mul .one .one) (.atom entry1253)) expr1764) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1250)) expr2504) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1248)) (.mul (.mul .one .one) (.atom entry1194))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1247)) (.mul (.mul .one .one) (.atom entry1189))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1249)) (.mul (.mul .one .one) (.atom entry1206))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1251)) (.mul (.mul .one .one) (.atom entry1221))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1252)) (.mul (.mul .one .one) (.atom entry1233))) (.nat 2)), (.div (.add expr2552 expr2552) (.nat 2)),
  (.div (.add expr2556 expr2556) (.nat 2)), expr1772,
  expr1776, expr1780,
  expr1786, (.div (.add expr2222 expr2220) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1264)) (.mul (.mul .one .one) (.atom entry1208))) (.nat 2)), expr1792,
  (.div (.add (.mul (.mul .one .one) (.atom entry1267)) (.mul (.mul .one .one) (.atom entry1235))) (.nat 2)), expr1796,
  (.div (.add (.mul (.mul .one .one) (.atom entry1269)) (.mul (.mul .one .one) (.atom entry1256))) (.nat 2)), expr1799,
  (.div (.add expr2580 expr2580) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1280)) (.mul (.mul .one .one) (.atom entry1238))) (.nat 2))]
def expr2644 : Term Entry := (.mul (.mul .one .one) (.atom entry1284))
def expr2648 : Term Entry := (.mul (.mul .one .one) (.atom entry1170))
def expr2652 : Term Entry := (.mul (.mul .one .one) (.atom entry1173))
def expr2656 : Term Entry := (.mul (.mul .one .one) (.atom entry1177))
def expr2658 : Term Entry := (.div (.add expr2656 expr2656) (.nat 2))
def expr2660 : Term Entry := (.mul (.mul .one .one) (.atom entry1180))
def baseBlocks472 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry1277)) (.mul (.mul .one .one) (.atom entry1212))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1275)) (.mul (.mul .one .one) (.atom entry1197))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1274)) (.mul (.mul .one .one) (.atom entry1192))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1276)) (.mul (.mul .one .one) (.atom entry1209))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1278)) (.mul (.mul .one .one) (.atom entry1224))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1279)) (.mul (.mul .one .one) (.atom entry1236))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1282)) (.mul (.mul .one .one) (.atom entry1260))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1281)) (.mul (.mul .one .one) (.atom entry1257))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1283)) (.mul (.mul .one .one) (.atom entry1272))) (.nat 2)), (.div (.add expr2644 expr2644) (.nat 2)),
  expr1802, expr1805,
  expr1808, expr1811,
  expr2228, (.div (.add expr2648 expr2648) (.nat 2)),
  expr1814, (.div (.add expr2652 expr2652) (.nat 2)),
  expr1817, expr2658,
  expr1820, (.div (.add expr2660 expr2660) (.nat 2)),
  expr1823, expr1826]
def expr2664 : Term Entry := (.mul (.mul .one .one) (.atom entry1156))
def expr2668 : Term Entry := (.mul (.mul .one .one) (.atom entry1159))
def expr2672 : Term Entry := (.mul (.mul .one .one) (.atom entry1163))
def expr2676 : Term Entry := (.mul (.mul .one .one) (.atom entry1166))
def expr2679 : Term Entry := (.mul (.mul .one .one) (.atom entry1149))
def expr2681 : Term Entry := (.div (.add expr2679 expr2679) (.nat 2))
def expr2682 : Term Entry := (.mul (.mul .one .one) (.atom entry1102))
def expr2684 : Term Entry := (.div (.add expr2682 expr2682) (.nat 2))
def expr2685 : Term Entry := (.mul (.mul .one .one) (.atom entry1076))
def expr2687 : Term Entry := (.div (.add expr2685 expr2685) (.nat 2))
def expr2688 : Term Entry := (.mul (.mul .one .one) (.atom entry1061))
def expr2690 : Term Entry := (.div (.add expr2688 expr2688) (.nat 2))
def expr2691 : Term Entry := (.mul (.mul .one .one) (.atom entry1056))
def expr2693 : Term Entry := (.div (.add expr2691 expr2691) (.nat 2))
def expr2695 : Term Entry := (.mul (.mul .one .one) (.atom entry1051))
def expr2697 : Term Entry := (.div (.add expr2695 expr2695) (.nat 2))
def expr2699 : Term Entry := (.mul (.mul .one .one) (.atom entry1048))
def expr2701 : Term Entry := (.div (.add expr2699 expr2699) (.nat 2))
def expr2702 : Term Entry := (.mul (.mul .one .one) (.atom entry1088))
def expr2704 : Term Entry := (.div (.add expr2702 expr2702) (.nat 2))
def baseBlocks496 : List (Term Entry) := [
  expr1830, expr1834,
  expr1838, expr2232,
  (.div (.add expr2664 expr2664) (.nat 2)), expr1842,
  (.div (.add expr2668 expr2668) (.nat 2)), expr1846,
  (.div (.add expr2672 expr2672) (.nat 2)), expr1850,
  (.div (.add expr2676 expr2676) (.nat 2)), expr1856,
  expr1860, expr2681,
  expr2684, expr2687,
  expr2687, expr2690,
  expr2693, expr2690,
  expr2693, expr2697,
  expr2701, expr2704]
def expr2707 : Term Entry := (.mul (.mul .one .one) (.atom entry1073))
def expr2709 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1083)) expr2707) (.nat 2))
def expr2713 : Term Entry := (.mul (.mul .one .one) (.atom entry1058))
def expr2715 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1080)) expr2713) (.nat 2))
def expr2719 : Term Entry := (.mul (.mul .one .one) (.atom entry1053))
def expr2721 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1078)) expr2719) (.nat 2))
def expr2723 : Term Entry := (.mul (.mul .one .one) (.atom entry1081))
def expr2725 : Term Entry := (.div (.add expr2723 expr2723) (.nat 2))
def expr2726 : Term Entry := (.mul (.mul .one .one) (.atom entry1124))
def expr2728 : Term Entry := (.div (.add expr2726 expr2726) (.nat 2))
def expr2729 : Term Entry := (.mul (.mul .one .one) (.atom entry1109))
def expr2731 : Term Entry := (.div (.add expr2729 expr2702) (.nat 2))
def expr2732 : Term Entry := (.mul (.mul .one .one) (.atom entry1106))
def expr2734 : Term Entry := (.div (.add expr2732 expr2707) (.nat 2))
def expr2738 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1104)) expr2713) (.nat 2))
def expr2742 : Term Entry := (.mul (.mul .one .one) (.atom entry1085))
def expr2744 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1107)) expr2742) (.nat 2))
def expr2745 : Term Entry := (.mul (.mul .one .one) (.atom entry1121))
def expr2747 : Term Entry := (.div (.add expr2745 expr2745) (.nat 2))
def expr2748 : Term Entry := (.mul (.mul .one .one) (.atom entry1136))
def expr2750 : Term Entry := (.div (.add expr2748 expr2748) (.nat 2))
def expr2752 : Term Entry := (.mul (.mul .one .one) (.atom entry1100))
def expr2754 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1131)) expr2752) (.nat 2))
def expr2756 : Term Entry := (.mul (.mul .one .one) (.atom entry1074))
def expr2758 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1128)) expr2756) (.nat 2))
def expr2762 : Term Entry := (.mul (.mul .one .one) (.atom entry1059))
def expr2764 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1126)) expr2762) (.nat 2))
def expr2770 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1129)) (.mul (.mul .one .one) (.atom entry1086))) (.nat 2))
def expr2774 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1133)) (.mul (.mul .one .one) (.atom entry1122))) (.nat 2))
def expr2775 : Term Entry := (.mul (.mul .one .one) (.atom entry1134))
def expr2777 : Term Entry := (.div (.add expr2775 expr2775) (.nat 2))
def expr2778 : Term Entry := (.mul (.mul .one .one) (.atom entry1044))
def expr2780 : Term Entry := (.div (.add expr2778 expr2778) (.nat 2))
def expr2782 : Term Entry := (.mul (.mul .one .one) (.atom entry1037))
def expr2784 : Term Entry := (.div (.add expr2782 expr2782) (.nat 2))
def expr2786 : Term Entry := (.mul (.mul .one .one) (.atom entry1034))
def expr2788 : Term Entry := (.div (.add expr2786 expr2786) (.nat 2))
def expr2790 : Term Entry := (.mul (.mul .one .one) (.atom entry1032))
def expr2792 : Term Entry := (.div (.add expr2790 expr2790) (.nat 2))
def expr2794 : Term Entry := (.mul (.mul .one .one) (.atom entry1035))
def expr2796 : Term Entry := (.div (.add expr2794 expr2794) (.nat 2))
def expr2798 : Term Entry := (.mul (.mul .one .one) (.atom entry1041))
def expr2800 : Term Entry := (.div (.add expr2798 expr2798) (.nat 2))
def expr2802 : Term Entry := (.mul (.mul .one .one) (.atom entry1042))
def expr2804 : Term Entry := (.div (.add expr2802 expr2802) (.nat 2))
def baseBlocks520 : List (Term Entry) := [
  expr2709, expr2715,
  expr2721, expr2725,
  expr2728, expr2731,
  expr2734, expr2738,
  expr2744, expr2747,
  expr2750, expr2754,
  expr2758, expr2764,
  expr2770, expr2774,
  expr2777, expr2780,
  expr2784, expr2788,
  expr2792, expr2796,
  expr2800, expr2804]
def expr2805 : Term Entry := (.mul (.mul .one .one) (.atom entry1153))
def expr2807 : Term Entry := (.div (.add expr2805 expr2805) (.nat 2))
def expr2809 : Term Entry := (.mul (.mul .one .one) (.atom entry1030))
def expr2811 : Term Entry := (.div (.add expr2809 expr2809) (.nat 2))
def expr2813 : Term Entry := (.mul (.mul .one .one) (.atom entry1023))
def expr2815 : Term Entry := (.div (.add expr2813 expr2813) (.nat 2))
def expr2817 : Term Entry := (.mul (.mul .one .one) (.atom entry1020))
def expr2819 : Term Entry := (.div (.add expr2817 expr2817) (.nat 2))
def expr2821 : Term Entry := (.mul (.mul .one .one) (.atom entry1018))
def expr2823 : Term Entry := (.div (.add expr2821 expr2821) (.nat 2))
def expr2825 : Term Entry := (.mul (.mul .one .one) (.atom entry1021))
def expr2827 : Term Entry := (.div (.add expr2825 expr2825) (.nat 2))
def expr2829 : Term Entry := (.mul (.mul .one .one) (.atom entry1027))
def expr2831 : Term Entry := (.div (.add expr2829 expr2829) (.nat 2))
def expr2833 : Term Entry := (.mul (.mul .one .one) (.atom entry1028))
def expr2835 : Term Entry := (.div (.add expr2833 expr2833) (.nat 2))
def expr2841 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1151)) (.mul (.mul .one .one) (.atom entry1152))) (.nat 2))
def expr2843 : Term Entry := (.mul (.mul .one .one) (.atom entry1150))
def expr2845 : Term Entry := (.div (.add expr2843 expr2843) (.nat 2))
def expr2846 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1149))
def expr2847 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1149))
def expr2850 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1102))
def expr2851 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1102))
def expr2853 : Term Entry := (.div (.add expr2850 expr2851) (.nat 2))
def expr2854 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1076))
def expr2855 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1076))
def expr2857 : Term Entry := (.div (.add expr2854 expr2855) (.nat 2))
def expr2861 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1061)) (.mul (.mul .one (.atom entry416)) (.atom entry1061))) (.nat 2))
def expr2862 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1088))
def expr2863 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1088))
def expr2866 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1124))
def expr2867 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1124))
def expr2869 : Term Entry := (.div (.add expr2866 expr2867) (.nat 2))
def expr2877 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1044)) (.mul (.mul .one (.atom entry416)) (.atom entry1044))) (.nat 2))
def expr2878 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry1030))
def expr2879 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry1030))
def expr2882 : Term Entry := (.mul expr1899 (.atom entry1149))
def expr2885 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1149))
def expr2886 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1149))
def expr2889 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1102))
def expr2890 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1102))
def expr2892 : Term Entry := (.div (.add expr2889 expr2890) (.nat 2))
def expr2893 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry1076))
def expr2894 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry1076))

#print axioms expr2894
end Erdos1020.Slice.Traces.Moments.Code
