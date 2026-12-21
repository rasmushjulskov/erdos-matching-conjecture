import Erdos1020General.CodeRows08

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def baseBlocks1648 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry943)) (.mul (.mul .one (.atom entry1342)) (.atom entry943))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry979)) (.mul (.mul .one (.atom entry1342)) (.atom entry979))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry991)) (.mul (.mul .one (.atom entry1342)) (.atom entry991))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry899)) (.mul (.mul .one (.atom entry1342)) (.atom entry899))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry887)) (.mul (.mul .one (.atom entry1342)) (.atom entry887))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry1004)) (.mul expr2383 (.atom entry1004))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry1004)) (.mul expr2389 (.atom entry1004))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry957)) (.mul expr2383 (.atom entry957))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry957)) (.mul expr2389 (.atom entry957))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry979)) (.mul expr2383 (.atom entry979))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry979)) (.mul expr2389 (.atom entry979))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry931)) (.mul expr2383 (.atom entry931))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry931)) (.mul expr2389 (.atom entry931))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry911)) (.mul (.mul .one (.atom entry1342)) (.atom entry911))) (.nat 2)),
  (.div (.add (.mul expr2421 (.atom entry1004)) (.mul expr2423 (.atom entry1004))) (.nat 2)), (.div (.add expr6309 expr6309) (.nat 2)),
  expr5581, expr5585,
  expr5589, expr5589,
  expr5593, expr5597,
  expr5593, expr5597]
def expr6333 : Term Entry := (.mul (.mul .one .one) (.atom entry919))
def baseBlocks1672 : List (Term Entry) := [
  expr5601, expr5605,
  expr5597, expr5601,
  expr5605, expr6105,
  expr6157, (.div (.add expr5613 expr5613) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry923)) expr5619) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry920)) expr5625) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry918)) expr6107) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry917)) (.mul (.mul .one .one) (.atom entry902))) (.nat 2)),
  (.div (.add expr6333 expr6333) (.nat 2)), expr5609,
  expr5615, expr5621,
  expr5627, (.div (.add expr6109 expr6107) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry934)) (.mul (.mul .one .one) (.atom entry921))) (.nat 2)), expr5631,
  (.div (.add expr5665 expr5665) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry950)) expr5671) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry947)) expr5677) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry945)) expr6117) (.nat 2))]
def expr6377 : Term Entry := (.mul (.mul .one .one) (.atom entry949))
def expr6385 : Term Entry := (.mul (.mul .one .one) (.atom entry925))
def expr6433 : Term Entry := (.mul (.mul .one .one) (.atom entry973))
def expr6437 : Term Entry := (.mul (.mul .one .one) (.atom entry972))
def baseBlocks1696 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry944)) (.mul (.mul .one .one) (.atom entry905))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry946)) (.mul (.mul .one .one) (.atom entry922))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry948)) (.mul (.mul .one .one) (.atom entry937))) (.nat 2)), (.div (.add expr6377 expr6377) (.nat 2)),
  expr5635, expr5639,
  expr5643, expr5647,
  (.div (.add expr6113 expr5625) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry960)) expr6385) (.nat 2)),
  expr5653, (.div (.add (.mul (.mul .one .one) (.atom entry963)) (.mul (.mul .one .one) (.atom entry952))) (.nat 2)),
  expr5657, expr5657,
  (.div (.add (.mul (.mul .one .one) (.atom entry971)) expr5651) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry968)) expr6385) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry966)) (.mul (.mul .one .one) (.atom entry912))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry965)) (.mul (.mul .one .one) (.atom entry907))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry967)) (.mul (.mul .one .one) (.atom entry924))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry969)) (.mul (.mul .one .one) (.atom entry939))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry970)) (.mul (.mul .one .one) (.atom entry951))) (.nat 2)), (.div (.add expr6433 expr6433) (.nat 2)),
  (.div (.add expr6437 expr6437) (.nat 2)), expr5661]
def expr6461 : Term Entry := (.mul (.mul .one .one) (.atom entry1003))
def expr6525 : Term Entry := (.mul (.mul .one .one) (.atom entry1002))
def baseBlocks1720 : List (Term Entry) := [
  expr5667, expr5673,
  expr5679, (.div (.add expr6119 expr6117) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry982)) (.mul (.mul .one .one) (.atom entry926))) (.nat 2)), expr5685,
  (.div (.add (.mul (.mul .one .one) (.atom entry985)) (.mul (.mul .one .one) (.atom entry953))) (.nat 2)), expr5691,
  (.div (.add (.mul (.mul .one .one) (.atom entry987)) (.mul (.mul .one .one) (.atom entry974))) (.nat 2)), expr5695,
  (.div (.add expr6461 expr6461) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry998)) (.mul (.mul .one .one) (.atom entry956))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry995)) (.mul (.mul .one .one) (.atom entry930))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry993)) (.mul (.mul .one .one) (.atom entry915))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry992)) (.mul (.mul .one .one) (.atom entry910))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry994)) (.mul (.mul .one .one) (.atom entry927))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry996)) (.mul (.mul .one .one) (.atom entry942))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry997)) (.mul (.mul .one .one) (.atom entry954))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1000)) (.mul (.mul .one .one) (.atom entry978))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry999)) (.mul (.mul .one .one) (.atom entry975))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1001)) (.mul (.mul .one .one) (.atom entry990))) (.nat 2)), (.div (.add expr6525 expr6525) (.nat 2)),
  expr5699, expr5703]
def expr6529 : Term Entry := (.mul (.mul .one .one) (.atom entry890))
def expr6533 : Term Entry := (.mul (.mul .one .one) (.atom entry893))
def expr6537 : Term Entry := (.mul (.mul .one .one) (.atom entry895))
def expr6541 : Term Entry := (.mul (.mul .one .one) (.atom entry898))
def expr6545 : Term Entry := (.mul (.mul .one .one) (.atom entry878))
def expr6549 : Term Entry := (.mul (.mul .one .one) (.atom entry881))
def expr6553 : Term Entry := (.mul (.mul .one .one) (.atom entry883))
def expr6557 : Term Entry := (.mul (.mul .one .one) (.atom entry886))
def baseBlocks1744 : List (Term Entry) := [
  expr5707, expr5711,
  expr6125, (.div (.add expr6529 expr6529) (.nat 2)),
  expr5715, (.div (.add expr6533 expr6533) (.nat 2)),
  expr5719, (.div (.add expr6537 expr6537) (.nat 2)),
  expr5723, (.div (.add expr6541 expr6541) (.nat 2)),
  expr5727, expr5731,
  expr5735, expr5739,
  expr5743, expr6129,
  (.div (.add expr6545 expr6545) (.nat 2)), expr5747,
  (.div (.add expr6549 expr6549) (.nat 2)), expr5751,
  (.div (.add expr6553 expr6553) (.nat 2)), expr5755,
  (.div (.add expr6557 expr6557) (.nat 2)), expr5761]
def expr6568 : Term Entry := (.mul expr1899 (.atom entry1181))
def expr6575 : Term Entry := (.mul expr1947 (.atom entry1181))
def expr6580 : Term Entry := (.sub (.sub .one (.arg (.name .Fm))) expr212)
def expr6583 : Term Entry := (.add (.mul expr6580 expr1701) (.mul (.arg (.name .rho)) expr1824))
def expr6588 : Term Entry := (.add (.mul expr6580 expr1704) (.mul (.arg (.name .rho)) expr1828))
def baseBlocks1768 : List (Term Entry) := [
  expr5765, expr1802,
  expr1805, expr1808,
  expr1817, (.div (.add (.mul (.mul .one .one) (.atom entry1176)) expr1812) (.nat 2)),
  expr2658, expr1808,
  expr1811, (.div (.add expr2648 (.mul (.mul .one .one) (.atom entry1175))) (.nat 2)),
  expr2228, expr1894,
  expr1969, expr2045,
  expr2137, (.div (.add expr6568 expr6568) (.nat 2)),
  expr1936, expr2002,
  expr2094, expr2180,
  (.div (.add (.mul expr1941 (.atom entry1181)) (.mul expr1943 (.atom entry1181))) (.nat 2)), (.div (.add expr6575 expr6575) (.nat 2)),
  (.div (.add expr6583 expr6583) (.nat 2)), (.div (.add expr6588 expr6588) (.nat 2))]
def expr6593 : Term Entry := (.add (.mul expr6580 expr1707) (.mul (.arg (.name .rho)) expr1832))
def expr6595 : Term Entry := (.div (.add expr6593 expr6593) (.nat 2))
def expr6598 : Term Entry := (.add (.mul expr6580 expr1748) (.mul (.arg (.name .rho)) expr1844))
def expr6613 : Term Entry := (.add (.mul expr6580 expr1767) (.mul (.arg (.name .rho)) expr2672))
def expr6618 : Term Entry := (.add (.mul expr6580 expr1710) (.mul (.arg (.name .rho)) expr1836))
def expr6633 : Term Entry := (.add (.mul expr6580 expr1713) (.mul (.arg (.name .rho)) expr2230))
def expr6671 : Term Entry := (.add (.mul expr6580 expr1900) (.mul (.arg (.name .rho)) (.mul expr1899 (.atom entry1167))))
def expr6719 : Term Entry := (.add (.mul expr6580 expr1948) (.mul (.arg (.name .rho)) (.mul expr1947 (.atom entry1167))))
def baseBlocks1792 : List (Term Entry) := [
  expr6595, (.div (.add expr6598 expr6598) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1751) (.mul (.arg (.name .rho)) (.mul (.mul .one .one) (.atom entry1162)))) (.add (.mul expr6580 expr1724) (.mul (.arg (.name .rho)) expr1840))) (.nat 2)), (.div (.add expr6613 expr6613) (.nat 2)),
  expr6595, (.div (.add expr6618 expr6618) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1729) (.mul (.arg (.name .rho)) expr2664)) (.add (.mul expr6580 expr1754) (.mul (.arg (.name .rho)) (.mul (.mul .one .one) (.atom entry1161))))) (.nat 2)), (.div (.add expr6633 expr6633) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1862) (.mul (.arg (.name .rho)) expr1895)) (.add (.mul expr6580 expr1864) (.mul (.arg (.name .rho)) expr1896))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1867) (.mul (.arg (.name .rho)) expr1970)) (.add (.mul expr6580 expr1868) (.mul (.arg (.name .rho)) expr1971))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1883) (.mul (.arg (.name .rho)) expr2046)) (.add (.mul expr6580 expr1884) (.mul (.arg (.name .rho)) expr2047))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1871) (.mul (.arg (.name .rho)) expr2138)) (.add (.mul expr6580 expr1872) (.mul (.arg (.name .rho)) expr2139))) (.nat 2)),
  (.div (.add expr6671 expr6671) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1904) (.mul (.arg (.name .rho)) expr1937)) (.add (.mul expr6580 expr1906) (.mul (.arg (.name .rho)) expr1938))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1909) (.mul (.arg (.name .rho)) expr2003)) (.add (.mul expr6580 expr1910) (.mul (.arg (.name .rho)) expr2004))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1925) (.mul (.arg (.name .rho)) expr2095)) (.add (.mul expr6580 expr1926) (.mul (.arg (.name .rho)) expr2096))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr1913) (.mul (.arg (.name .rho)) expr2181)) (.add (.mul expr6580 expr1914) (.mul (.arg (.name .rho)) expr2182))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr1942) (.mul (.arg (.name .rho)) (.mul expr1941 (.atom entry1167)))) (.add (.mul expr6580 expr1944) (.mul (.arg (.name .rho)) (.mul expr1943 (.atom entry1167))))) (.nat 2)),
  (.div (.add expr6719 expr6719) (.nat 2)), expr2780,
  expr2784, expr2788,
  expr2800, (.div (.add (.mul (.mul .one .one) (.atom entry1039)) expr2794) (.nat 2))]
def expr6730 : Term Entry := (.mul expr1899 (.atom entry1044))
def expr6737 : Term Entry := (.mul expr1947 (.atom entry1044))
def expr6742 : Term Entry := (.add (.mul expr6580 expr2679) (.mul (.arg (.name .rho)) expr2809))
def expr6747 : Term Entry := (.add (.mul expr6580 expr2682) (.mul (.arg (.name .rho)) expr2813))
def expr6752 : Term Entry := (.add (.mul expr6580 expr2685) (.mul (.arg (.name .rho)) expr2817))
def expr6754 : Term Entry := (.div (.add expr6752 expr6752) (.nat 2))
def expr6757 : Term Entry := (.add (.mul expr6580 expr2726) (.mul (.arg (.name .rho)) expr2829))
def expr6772 : Term Entry := (.add (.mul expr6580 expr2745) (.mul (.arg (.name .rho)) expr3633))
def expr6777 : Term Entry := (.add (.mul expr6580 expr2688) (.mul (.arg (.name .rho)) expr2821))
def baseBlocks1816 : List (Term Entry) := [
  expr3619, expr2788,
  expr2792, (.div (.add expr3609 (.mul (.mul .one .one) (.atom entry1038))) (.nat 2)),
  expr3205, expr2877,
  expr2946, expr3022,
  expr3114, (.div (.add expr6730 expr6730) (.nat 2)),
  expr2916, expr2979,
  expr3071, expr3157,
  (.div (.add (.mul expr1941 (.atom entry1044)) (.mul expr1943 (.atom entry1044))) (.nat 2)), (.div (.add expr6737 expr6737) (.nat 2)),
  (.div (.add expr6742 expr6742) (.nat 2)), (.div (.add expr6747 expr6747) (.nat 2)),
  expr6754, (.div (.add expr6757 expr6757) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2729) (.mul (.arg (.name .rho)) (.mul (.mul .one .one) (.atom entry1025)))) (.add (.mul expr6580 expr2702) (.mul (.arg (.name .rho)) expr2825))) (.nat 2)), (.div (.add expr6772 expr6772) (.nat 2)),
  expr6754, (.div (.add expr6777 expr6777) (.nat 2))]
def expr6792 : Term Entry := (.add (.mul expr6580 expr2691) (.mul (.arg (.name .rho)) expr3207))
def expr6830 : Term Entry := (.add (.mul expr6580 expr2882) (.mul (.arg (.name .rho)) (.mul expr1899 (.atom entry1030))))
def expr6878 : Term Entry := (.add (.mul expr6580 expr2925) (.mul (.arg (.name .rho)) (.mul expr1947 (.atom entry1030))))
def expr6883 : Term Entry := (.mul expr220 (.sub (.sub .one (.arg (.name .B))) expr212))
def expr6888 : Term Entry := (.sub expr4721 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4622) (.mul (.div .one (.arg (.name .m))) expr4747))))
def expr6895 : Term Entry := (.sub expr4724 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4625) (.mul (.div .one (.arg (.name .m))) expr4751))))
def expr6902 : Term Entry := (.sub expr4727 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4628) (.mul (.div .one (.arg (.name .m))) expr4755))))
def expr6904 : Term Entry := (.div (.add expr6902 expr6902) (.nat 2))
def expr6909 : Term Entry := (.sub expr4736 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4668) (.mul (.div .one (.arg (.name .m))) expr4767))))
def expr6931 : Term Entry := (.sub expr5555 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4687) (.mul (.div .one (.arg (.name .m))) expr5571))))
def expr6938 : Term Entry := (.sub expr4730 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4631) (.mul (.div .one (.arg (.name .m))) expr4759))))
def expr6961 : Term Entry := (.sub expr5141 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4634) (.mul (.div .one (.arg (.name .m))) expr5145))))
def baseBlocks1840 : List (Term Entry) := [
  (.div (.add (.add (.mul expr6580 expr2707) (.mul (.arg (.name .rho)) expr3625)) (.add (.mul expr6580 expr2732) (.mul (.arg (.name .rho)) (.mul (.mul .one .one) (.atom entry1024))))) (.nat 2)), (.div (.add expr6792 expr6792) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2846) (.mul (.arg (.name .rho)) expr2878)) (.add (.mul expr6580 expr2847) (.mul (.arg (.name .rho)) expr2879))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2850) (.mul (.arg (.name .rho)) expr2947)) (.add (.mul expr6580 expr2851) (.mul (.arg (.name .rho)) expr2948))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2866) (.mul (.arg (.name .rho)) expr3023)) (.add (.mul expr6580 expr2867) (.mul (.arg (.name .rho)) expr3024))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2854) (.mul (.arg (.name .rho)) expr3115)) (.add (.mul expr6580 expr2855) (.mul (.arg (.name .rho)) expr3116))) (.nat 2)),
  (.div (.add expr6830 expr6830) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2885) (.mul (.arg (.name .rho)) expr2917)) (.add (.mul expr6580 expr2886) (.mul (.arg (.name .rho)) expr2918))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2889) (.mul (.arg (.name .rho)) expr2980)) (.add (.mul expr6580 expr2890) (.mul (.arg (.name .rho)) expr2981))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2905) (.mul (.arg (.name .rho)) expr3072)) (.add (.mul expr6580 expr2906) (.mul (.arg (.name .rho)) expr3073))) (.nat 2)),
  (.div (.add (.add (.mul expr6580 expr2893) (.mul (.arg (.name .rho)) expr3158)) (.add (.mul expr6580 expr2894) (.mul (.arg (.name .rho)) expr3159))) (.nat 2)), (.div (.add (.add (.mul expr6580 expr2921) (.mul (.arg (.name .rho)) (.mul expr1941 (.atom entry1030)))) (.add (.mul expr6580 expr2922) (.mul (.arg (.name .rho)) (.mul expr1943 (.atom entry1030))))) (.nat 2)),
  (.div (.add expr6878 expr6878) (.nat 2)), (.div (.add expr6888 expr6888) (.nat 2)),
  (.div (.add expr6895 expr6895) (.nat 2)), expr6904,
  (.div (.add expr6909 expr6909) (.nat 2)), (.div (.add (.sub (.mul (.mul .one .one) (.atom entry720)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4671) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one .one) (.atom entry706)))))) (.sub expr4733 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4645) (.mul (.div .one (.arg (.name .m))) expr4763))))) (.nat 2)),
  (.div (.add expr6931 expr6931) (.nat 2)), expr6904,
  (.div (.add expr6938 expr6938) (.nat 2)), (.div (.add (.sub expr5547 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4649) (.mul (.div .one (.arg (.name .m))) expr5563)))) (.sub (.mul (.mul .one .one) (.atom entry719)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4674) (.mul (.div .one (.arg (.name .m))) (.mul (.mul .one .one) (.atom entry705))))))) (.nat 2)),
  (.div (.add expr6961 expr6961) (.nat 2)), (.div (.add (.sub expr4812 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4784) (.mul (.div .one (.arg (.name .m))) expr4816)))) (.sub expr4813 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4785) (.mul (.div .one (.arg (.name .m))) expr4817))))) (.nat 2))]
def expr7018 : Term Entry := (.sub (.mul expr1899 (.atom entry725)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1899 (.atom entry863))) (.mul (.div .one (.arg (.name .m))) (.mul expr1899 (.atom entry711))))))
def expr7083 : Term Entry := (.add (.sub (.mul expr1941 (.atom entry725)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1941 (.atom entry863))) (.mul (.div .one (.arg (.name .m))) (.mul expr1941 (.atom entry711)))))) (.sub (.mul expr1943 (.atom entry725)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1943 (.atom entry863))) (.mul (.div .one (.arg (.name .m))) (.mul expr1943 (.atom entry711)))))))
def expr7091 : Term Entry := (.sub (.mul expr1947 (.atom entry725)) (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 (.mul expr1947 (.atom entry863))) (.mul (.div .one (.arg (.name .m))) (.mul expr1947 (.atom entry711))))))
def expr7095 : Term Entry := (.sub (.atom entry1239) (.add expr782 .zero))
def expr7100 : Term Entry := (.sub (.atom entry1213) (.add expr62 (.add expr875 .zero)))
def expr7104 : Term Entry := (.add expr126 (.add expr1003 .zero))
def expr7107 : Term Entry := (.sub (.atom entry1198) (.add expr107 (.add expr126 expr7104)))
def expr7109 : Term Entry := (.div (.add expr7107 expr7107) (.nat 2))
def expr7110 : Term Entry := (.sub (.atom entry1261) (.add expr875 .zero))
def expr7113 : Term Entry := (.sub (.atom entry1246) expr7104)
def expr7115 : Term Entry := (.div (.add expr7113 expr7113) (.nat 2))
def expr7116 : Term Entry := (.sub (.atom entry1273) (.add expr1003 .zero))
def expr7117 : Term Entry := (.add expr176 (.add expr1003 .zero))
def expr7119 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub expr7117 expr7104))
def expr7123 : Term Entry := (.sub (.atom entry1225) expr7117)
def expr7130 : Term Entry := (.add (.div (.sub (.mul (.div (.atom entry1342) expr13) (.atom entry863)) (.atom entry858)) (.arg (.name .m))) .zero)
def expr7133 : Term Entry := (.add expr1418 (.add expr1218 (.add expr1030 expr7130)))
def expr7144 : Term Entry := (.sub (.atom entry1258) (.add expr1218 expr7130))
def expr7156 : Term Entry := (.add (.div (.sub (.mul (.div (.atom entry1343) expr13) (.atom entry863)) (.atom entry859)) (.arg (.name .m))) .zero)
def expr7160 : Term Entry := (.sub (.atom entry1222) (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry827)) (.atom entry787)) (.arg (.name .m))) (.add expr1245 (.add expr1245 expr7156))))
def expr7164 : Term Entry := (.add expr922 (.add expr1030 (.add expr1030 expr7130)))
def expr7169 : Term Entry := (.sub (.atom entry1193) (.add expr1329 (.add expr922 (.add expr922 (.add expr1030 expr7164)))))
def expr7172 : Term Entry := (.sub (.atom entry1243) expr7164)
def expr7174 : Term Entry := (.div (.add expr7172 expr7172) (.nat 2))
def expr7180 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry791)) (.atom entry813)) (.arg (.name .m)))
def expr7183 : Term Entry := (.div (.sub (.mul (.div (.atom entry1342) expr13) (.atom entry808)) (.atom entry853)) (.arg (.name .m)))
def expr7185 : Term Entry := (.add expr7180 (.add expr7183 (.add expr1245 expr7156)))
def expr7196 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry815)) (.atom entry822)) (.arg (.name .m)))
def expr7199 : Term Entry := (.add expr1057 (.add expr7183 (.add expr7183 expr7156)))
def expr7203 : Term Entry := (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry812)) (.atom entry781)) (.arg (.name .m))) (.add expr7196 (.add expr7196 (.add expr1245 expr7199))))
def baseBlocks1864 : List (Term Entry) := [
  (.div (.add (.sub expr4881 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4788) (.mul (.div .one (.arg (.name .m))) expr4885)))) (.sub expr4882 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4789) (.mul (.div .one (.arg (.name .m))) expr4886))))) (.nat 2)), (.div (.add (.sub expr4957 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4804) (.mul (.div .one (.arg (.name .m))) expr4961)))) (.sub expr4958 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4805) (.mul (.div .one (.arg (.name .m))) expr4962))))) (.nat 2)),
  (.div (.add (.sub expr5049 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4792) (.mul (.div .one (.arg (.name .m))) expr5053)))) (.sub expr5050 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4793) (.mul (.div .one (.arg (.name .m))) expr5054))))) (.nat 2)), (.div (.add expr7018 expr7018) (.nat 2)),
  (.div (.add (.sub expr4851 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4823) (.mul (.div .one (.arg (.name .m))) expr4855)))) (.sub expr4852 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4824) (.mul (.div .one (.arg (.name .m))) expr4856))))) (.nat 2)), (.div (.add (.sub expr4914 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4827) (.mul (.div .one (.arg (.name .m))) expr4918)))) (.sub expr4915 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4828) (.mul (.div .one (.arg (.name .m))) expr4919))))) (.nat 2)),
  (.div (.add (.sub expr5006 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4843) (.mul (.div .one (.arg (.name .m))) expr5010)))) (.sub expr5007 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4844) (.mul (.div .one (.arg (.name .m))) expr5011))))) (.nat 2)), (.div (.add (.sub expr5092 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4831) (.mul (.div .one (.arg (.name .m))) expr5096)))) (.sub expr5093 (.mul (.div .one (.arg (.name .b))) (.add (.mul expr6883 expr4832) (.mul (.div .one (.arg (.name .m))) expr5097))))) (.nat 2)),
  (.div expr7083 (.nat 2)), (.div (.add expr7091 expr7091) (.nat 2)),
  (.div (.add expr7095 expr7095) (.nat 2)), (.div (.add expr7100 expr7100) (.nat 2)),
  expr7109, (.div (.add expr7110 expr7110) (.nat 2)),
  expr7115, (.div (.add (.add expr7116 expr7119) (.add expr7116 expr7119)) (.nat 2)),
  (.div (.add expr7123 expr7123) (.nat 2)), (.div (.add (.sub (.atom entry1220) expr7133) (.sub (.atom entry1210) (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry791)) (.atom entry771)) (.arg (.name .m))) (.add expr1030 (.add expr1218 expr7130))))) (.nat 2)),
  (.div (.add expr7144 expr7144) (.nat 2)), (.div (.add expr7160 expr7160) (.nat 2)),
  expr7109, (.div (.add expr7169 expr7169) (.nat 2)),
  expr7174, (.div (.add (.sub (.atom entry1195) (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry771)) (.atom entry755)) (.arg (.name .m))) (.add expr1057 (.add expr7180 (.add expr7183 expr7185))))) (.sub (.atom entry1217) expr7203)) (.nat 2))]
def expr7212 : Term Entry := (.div (.sub (.mul (.div (.atom entry1340) expr13) (.atom entry759)) (.atom entry810)) (.arg (.name .m)))
def expr7216 : Term Entry := (.add expr7212 (.add expr1057 (.add expr1057 (.add expr7183 expr7199))))
def expr7225 : Term Entry := (.sub (.atom entry1188) (.add (.div (.sub (.mul (.div (.atom entry1339) expr13) (.atom entry752)) (.atom entry747)) (.arg (.name .m))) (.add expr7212 (.add expr7212 (.add expr1057 (.add expr7212 (.add expr1057 (.add expr1057 (.add expr7183 expr7216)))))))))
def expr7228 : Term Entry := (.sub (.atom entry1268) (.add expr1030 expr7130))
def expr7230 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub expr7133 expr7164))
def expr7240 : Term Entry := (.sub (.atom entry1241) expr7216)
def expr7243 : Term Entry := (.sub (.atom entry1265) expr7199)
def expr7245 : Term Entry := (.mul (.div .one (.arg (.name .r))) (.sub expr7203 expr7216))
def expr7250 : Term Entry := (.sub expr7116 (.mul (.nat 3) expr7119))
def expr7254 : Term Entry := (.sub expr7228 (.mul (.nat 3) expr7230))
def expr7258 : Term Entry := (.sub expr7243 (.mul (.nat 3) expr7245))
def expr7264 : Term Entry := (.add (.sub (.mul expr263 expr7095) (.mul (.arg (.name .Cu)) expr7110)) expr7119)
def expr7270 : Term Entry := (.add (.sub (.mul expr263 expr7100) (.mul (.arg (.name .Cu)) expr7113)) expr7230)

#print axioms expr7270
end Erdos1020.Slice.Traces.Moments.Code
