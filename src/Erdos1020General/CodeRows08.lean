import Erdos1020General.CodeRows07

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr5587 : Term Entry := (.mul (.mul .one .one) (.atom entry931))
def expr5589 : Term Entry := (.div (.add expr5587 expr5587) (.nat 2))
def expr5591 : Term Entry := (.mul (.mul .one .one) (.atom entry916))
def expr5593 : Term Entry := (.div (.add expr5591 expr5591) (.nat 2))
def expr5595 : Term Entry := (.mul (.mul .one .one) (.atom entry911))
def expr5597 : Term Entry := (.div (.add expr5595 expr5595) (.nat 2))
def expr5599 : Term Entry := (.mul (.mul .one .one) (.atom entry906))
def expr5601 : Term Entry := (.div (.add expr5599 expr5599) (.nat 2))
def expr5603 : Term Entry := (.mul (.mul .one .one) (.atom entry903))
def expr5605 : Term Entry := (.div (.add expr5603 expr5603) (.nat 2))
def expr5607 : Term Entry := (.mul (.mul .one .one) (.atom entry943))
def expr5609 : Term Entry := (.div (.add expr5607 expr5607) (.nat 2))
def expr5613 : Term Entry := (.mul (.mul .one .one) (.atom entry928))
def expr5615 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry938)) expr5613) (.nat 2))
def expr5619 : Term Entry := (.mul (.mul .one .one) (.atom entry913))
def expr5621 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry935)) expr5619) (.nat 2))
def expr5625 : Term Entry := (.mul (.mul .one .one) (.atom entry908))
def expr5627 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry933)) expr5625) (.nat 2))
def expr5629 : Term Entry := (.mul (.mul .one .one) (.atom entry936))
def expr5631 : Term Entry := (.div (.add expr5629 expr5629) (.nat 2))
def expr5633 : Term Entry := (.mul (.mul .one .one) (.atom entry979))
def expr5635 : Term Entry := (.div (.add expr5633 expr5633) (.nat 2))
def expr5639 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry964)) expr5607) (.nat 2))
def expr5643 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry961)) expr5613) (.nat 2))
def expr5647 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry959)) expr5619) (.nat 2))
def expr5651 : Term Entry := (.mul (.mul .one .one) (.atom entry940))
def expr5653 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry962)) expr5651) (.nat 2))
def expr5655 : Term Entry := (.mul (.mul .one .one) (.atom entry976))
def expr5657 : Term Entry := (.div (.add expr5655 expr5655) (.nat 2))
def expr5659 : Term Entry := (.mul (.mul .one .one) (.atom entry991))
def expr5661 : Term Entry := (.div (.add expr5659 expr5659) (.nat 2))
def expr5665 : Term Entry := (.mul (.mul .one .one) (.atom entry955))
def expr5667 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry986)) expr5665) (.nat 2))
def expr5671 : Term Entry := (.mul (.mul .one .one) (.atom entry929))
def expr5673 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry983)) expr5671) (.nat 2))
def expr5677 : Term Entry := (.mul (.mul .one .one) (.atom entry914))
def expr5679 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry981)) expr5677) (.nat 2))
def expr5685 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry984)) (.mul (.mul .one .one) (.atom entry941))) (.nat 2))
def baseBlocks1456 : List (Term Entry) := [
  expr5589, expr5589,
  expr5593, expr5597,
  expr5593, expr5597,
  expr5601, expr5605,
  expr5609, expr5615,
  expr5621, expr5627,
  expr5631, expr5635,
  expr5639, expr5643,
  expr5647, expr5653,
  expr5657, expr5661,
  expr5667, expr5673,
  expr5679, expr5685]
def expr5691 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry988)) (.mul (.mul .one .one) (.atom entry977))) (.nat 2))
def expr5693 : Term Entry := (.mul (.mul .one .one) (.atom entry989))
def expr5695 : Term Entry := (.div (.add expr5693 expr5693) (.nat 2))
def expr5697 : Term Entry := (.mul (.mul .one .one) (.atom entry899))
def expr5699 : Term Entry := (.div (.add expr5697 expr5697) (.nat 2))
def expr5701 : Term Entry := (.mul (.mul .one .one) (.atom entry894))
def expr5703 : Term Entry := (.div (.add expr5701 expr5701) (.nat 2))
def expr5705 : Term Entry := (.mul (.mul .one .one) (.atom entry891))
def expr5707 : Term Entry := (.div (.add expr5705 expr5705) (.nat 2))
def expr5709 : Term Entry := (.mul (.mul .one .one) (.atom entry889))
def expr5711 : Term Entry := (.div (.add expr5709 expr5709) (.nat 2))
def expr5713 : Term Entry := (.mul (.mul .one .one) (.atom entry892))
def expr5715 : Term Entry := (.div (.add expr5713 expr5713) (.nat 2))
def expr5717 : Term Entry := (.mul (.mul .one .one) (.atom entry896))
def expr5719 : Term Entry := (.div (.add expr5717 expr5717) (.nat 2))
def expr5721 : Term Entry := (.mul (.mul .one .one) (.atom entry897))
def expr5723 : Term Entry := (.div (.add expr5721 expr5721) (.nat 2))
def expr5725 : Term Entry := (.mul (.mul .one .one) (.atom entry1008))
def expr5727 : Term Entry := (.div (.add expr5725 expr5725) (.nat 2))
def expr5729 : Term Entry := (.mul (.mul .one .one) (.atom entry887))
def expr5731 : Term Entry := (.div (.add expr5729 expr5729) (.nat 2))
def expr5733 : Term Entry := (.mul (.mul .one .one) (.atom entry882))
def expr5735 : Term Entry := (.div (.add expr5733 expr5733) (.nat 2))
def expr5737 : Term Entry := (.mul (.mul .one .one) (.atom entry879))
def expr5739 : Term Entry := (.div (.add expr5737 expr5737) (.nat 2))
def expr5741 : Term Entry := (.mul (.mul .one .one) (.atom entry877))
def expr5743 : Term Entry := (.div (.add expr5741 expr5741) (.nat 2))
def expr5745 : Term Entry := (.mul (.mul .one .one) (.atom entry880))
def expr5747 : Term Entry := (.div (.add expr5745 expr5745) (.nat 2))
def expr5749 : Term Entry := (.mul (.mul .one .one) (.atom entry884))
def expr5751 : Term Entry := (.div (.add expr5749 expr5749) (.nat 2))
def expr5753 : Term Entry := (.mul (.mul .one .one) (.atom entry885))
def expr5755 : Term Entry := (.div (.add expr5753 expr5753) (.nat 2))
def expr5761 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry1006)) (.mul (.mul .one .one) (.atom entry1007))) (.nat 2))
def expr5763 : Term Entry := (.mul (.mul .one .one) (.atom entry1005))
def expr5765 : Term Entry := (.div (.add expr5763 expr5763) (.nat 2))
def expr5773 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry957)) (.mul (.mul .one (.atom entry416)) (.atom entry957))) (.nat 2))
def expr5777 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry931)) (.mul (.mul .one (.atom entry416)) (.atom entry931))) (.nat 2))
def expr5781 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry916)) (.mul (.mul .one (.atom entry416)) (.atom entry916))) (.nat 2))
def expr5782 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry943))
def expr5783 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry943))
def baseBlocks1480 : List (Term Entry) := [
  expr5691, expr5695,
  expr5699, expr5703,
  expr5707, expr5711,
  expr5715, expr5719,
  expr5723, expr5727,
  expr5731, expr5735,
  expr5739, expr5743,
  expr5747, expr5751,
  expr5755, expr5761,
  expr5765, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry1004)) (.mul (.mul .one (.atom entry416)) (.atom entry1004))) (.nat 2)),
  expr5773, expr5777,
  expr5781, (.div (.add expr5782 expr5783) (.nat 2))]
def expr5789 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry979)) (.mul (.mul .one (.atom entry416)) (.atom entry979))) (.nat 2))
def expr5802 : Term Entry := (.mul expr1899 (.atom entry1004))
def expr5812 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry957)) (.mul (.mul .one (.atom entry1358)) (.atom entry957))) (.nat 2))
def expr5816 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry931)) (.mul (.mul .one (.atom entry1358)) (.atom entry931))) (.nat 2))
def expr5820 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry916)) (.mul (.mul .one (.atom entry1358)) (.atom entry916))) (.nat 2))
def expr5821 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry943))
def expr5822 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry943))
def expr5828 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry979)) (.mul (.mul .one (.atom entry1358)) (.atom entry979))) (.nat 2))
def expr5845 : Term Entry := (.mul expr1947 (.atom entry1004))
def expr5848 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry911))
def expr5849 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry911))
def expr5851 : Term Entry := (.div (.add expr5848 expr5849) (.nat 2))
def expr5852 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry928))
def baseBlocks1504 : List (Term Entry) := [
  expr5789, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry991)) (.mul (.mul .one (.atom entry416)) (.atom entry991))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry899)) (.mul (.mul .one (.atom entry416)) (.atom entry899))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry887)) (.mul (.mul .one (.atom entry416)) (.atom entry887))) (.nat 2)),
  (.div (.add expr5802 expr5802) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry1004)) (.mul (.mul .one (.atom entry1358)) (.atom entry1004))) (.nat 2)),
  expr5812, expr5816,
  expr5820, (.div (.add expr5821 expr5822) (.nat 2)),
  expr5828, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry991)) (.mul (.mul .one (.atom entry1358)) (.atom entry991))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry899)) (.mul (.mul .one (.atom entry1358)) (.atom entry899))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry887)) (.mul (.mul .one (.atom entry1358)) (.atom entry887))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry1004)) (.mul expr1943 (.atom entry1004))) (.nat 2)), (.div (.add expr5845 expr5845) (.nat 2)),
  expr5773, expr5777,
  expr5781, expr5851,
  (.div (.add expr5852 (.mul (.mul .one (.atom entry416)) (.atom entry938))) (.nat 2)), (.div (.add expr5782 (.mul (.mul .one (.atom entry416)) (.atom entry964))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry955)) (.mul (.mul .one (.atom entry416)) (.atom entry986))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry894)) (.mul (.mul .one (.atom entry416)) (.atom entry894))) (.nat 2))]
def expr5880 : Term Entry := (.div (.add (.mul expr1899 (.atom entry931)) (.mul expr1899 (.atom entry931))) (.nat 2))
def expr5881 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry911))
def expr5882 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry911))
def expr5884 : Term Entry := (.div (.add expr5881 expr5882) (.nat 2))
def expr5885 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry928))
def expr5912 : Term Entry := (.div (.add (.mul expr1941 (.atom entry931)) (.mul expr1943 (.atom entry931))) (.nat 2))
def expr5915 : Term Entry := (.div (.add (.mul expr1947 (.atom entry931)) (.mul expr1947 (.atom entry931))) (.nat 2))
def baseBlocks1528 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry882)) (.mul (.mul .one (.atom entry416)) (.atom entry882))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry957)) (.mul expr1899 (.atom entry957))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry957)) (.mul expr1941 (.atom entry957))) (.nat 2)), expr5880,
  expr5812, expr5816,
  expr5820, expr5884,
  (.div (.add expr5885 (.mul (.mul .one (.atom entry1358)) (.atom entry938))) (.nat 2)), (.div (.add expr5821 (.mul (.mul .one (.atom entry1358)) (.atom entry964))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry955)) (.mul (.mul .one (.atom entry1358)) (.atom entry986))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry894)) (.mul (.mul .one (.atom entry1358)) (.atom entry894))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry882)) (.mul (.mul .one (.atom entry1358)) (.atom entry882))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry957)) (.mul expr1943 (.atom entry957))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry957)) (.mul expr1947 (.atom entry957))) (.nat 2)), expr5912,
  expr5915, expr5789,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry964)) expr5783) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry961)) (.mul (.mul .one (.atom entry416)) (.atom entry928))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry959)) (.mul (.mul .one (.atom entry416)) (.atom entry913))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry962)) (.mul (.mul .one (.atom entry416)) (.atom entry940))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry976)) (.mul (.mul .one (.atom entry416)) (.atom entry976))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry977)) (.mul (.mul .one (.atom entry416)) (.atom entry988))) (.nat 2))]
def baseBlocks1552 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry896)) (.mul (.mul .one (.atom entry416)) (.atom entry896))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry884)) (.mul (.mul .one (.atom entry416)) (.atom entry884))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry979)) (.mul expr1899 (.atom entry979))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry979)) (.mul expr1941 (.atom entry979))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry964)) (.mul expr1899 (.atom entry943))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry964)) (.mul expr1941 (.atom entry943))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry976)) (.mul expr1899 (.atom entry976))) (.nat 2)), expr5828,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry964)) expr5822) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry961)) (.mul (.mul .one (.atom entry1358)) (.atom entry928))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry959)) (.mul (.mul .one (.atom entry1358)) (.atom entry913))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry962)) (.mul (.mul .one (.atom entry1358)) (.atom entry940))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry976)) (.mul (.mul .one (.atom entry1358)) (.atom entry976))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry977)) (.mul (.mul .one (.atom entry1358)) (.atom entry988))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry896)) (.mul (.mul .one (.atom entry1358)) (.atom entry896))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry884)) (.mul (.mul .one (.atom entry1358)) (.atom entry884))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry979)) (.mul expr1943 (.atom entry979))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry979)) (.mul expr1947 (.atom entry979))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry964)) (.mul expr1943 (.atom entry943))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry964)) (.mul expr1947 (.atom entry943))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry976)) (.mul expr1943 (.atom entry976))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry976)) (.mul expr1947 (.atom entry976))) (.nat 2)),
  expr5777, expr5781]
def expr6016 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry906))
def expr6017 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry906))
def expr6059 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry906))
def expr6060 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry906))
def baseBlocks1576 : List (Term Entry) := [
  expr5851, (.div (.add expr6016 expr6017) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry913)) (.mul (.mul .one (.atom entry416)) (.atom entry935))) (.nat 2)), (.div (.add expr5852 (.mul (.mul .one (.atom entry416)) (.atom entry961))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry929)) (.mul (.mul .one (.atom entry416)) (.atom entry983))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry891)) (.mul (.mul .one (.atom entry416)) (.atom entry891))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry879)) (.mul (.mul .one (.atom entry416)) (.atom entry879))) (.nat 2)), expr5880,
  (.div (.add (.mul expr1943 (.atom entry931)) (.mul expr1941 (.atom entry931))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry916)) (.mul expr1899 (.atom entry916))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry916)) (.mul expr1941 (.atom entry916))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry928)) (.mul expr1899 (.atom entry961))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry928)) (.mul expr1941 (.atom entry961))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry911)) (.mul expr1899 (.atom entry911))) (.nat 2)),
  expr5816, expr5820,
  expr5884, (.div (.add expr6059 expr6060) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry913)) (.mul (.mul .one (.atom entry1358)) (.atom entry935))) (.nat 2)), (.div (.add expr5885 (.mul (.mul .one (.atom entry1358)) (.atom entry961))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry929)) (.mul (.mul .one (.atom entry1358)) (.atom entry983))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry891)) (.mul (.mul .one (.atom entry1358)) (.atom entry891))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry879)) (.mul (.mul .one (.atom entry1358)) (.atom entry879))) (.nat 2)), expr5912]
def expr6103 : Term Entry := (.mul (.mul .one .one) (.atom entry901))
def expr6105 : Term Entry := (.div (.add expr6103 expr6103) (.nat 2))
def expr6107 : Term Entry := (.mul (.mul .one .one) (.atom entry904))
def expr6109 : Term Entry := (.mul (.mul .one .one) (.atom entry932))
def expr6113 : Term Entry := (.mul (.mul .one .one) (.atom entry958))
def expr6117 : Term Entry := (.mul (.mul .one .one) (.atom entry909))
def expr6119 : Term Entry := (.mul (.mul .one .one) (.atom entry980))
def expr6123 : Term Entry := (.mul (.mul .one .one) (.atom entry888))
def expr6125 : Term Entry := (.div (.add expr6123 expr6123) (.nat 2))
def expr6127 : Term Entry := (.mul (.mul .one .one) (.atom entry876))
def expr6129 : Term Entry := (.div (.add expr6127 expr6127) (.nat 2))
def baseBlocks1600 : List (Term Entry) := [
  expr5915, (.div (.add (.mul expr1941 (.atom entry916)) (.mul expr1943 (.atom entry916))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry916)) (.mul expr1947 (.atom entry916))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry928)) (.mul expr1943 (.atom entry961))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry928)) (.mul expr1947 (.atom entry961))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry911)) (.mul expr1943 (.atom entry911))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry911)) (.mul expr1947 (.atom entry911))) (.nat 2)), expr5597,
  expr5601, expr5605,
  expr6105, (.div (.add expr6107 expr6109) (.nat 2)),
  (.div (.add expr5625 expr6113) (.nat 2)), (.div (.add expr6117 expr6119) (.nat 2)),
  expr6125, expr6129,
  (.div (.add expr5849 expr5848) (.nat 2)), (.div (.add expr5882 expr5881) (.nat 2)),
  (.div (.add expr6017 expr6016) (.nat 2)), (.div (.add expr6060 expr6059) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry908)) (.mul (.mul (.atom entry416) .one) (.atom entry958))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry908)) (.mul (.mul (.atom entry1358) .one) (.atom entry958))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry903)) (.mul (.mul (.atom entry416) .one) (.atom entry903))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry903)) (.mul (.mul (.atom entry1358) .one) (.atom entry903))) (.nat 2))]
def expr6155 : Term Entry := (.mul (.mul .one .one) (.atom entry900))
def expr6157 : Term Entry := (.div (.add expr6155 expr6155) (.nat 2))
def expr6230 : Term Entry := (.mul expr2339 (.atom entry1004))
def baseBlocks1624 : List (Term Entry) := [
  expr6157, (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry1004)) (.mul (.mul .one (.atom entry1341)) (.atom entry1004))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry957)) (.mul (.mul .one (.atom entry1341)) (.atom entry957))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry931)) (.mul (.mul .one (.atom entry1341)) (.atom entry931))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry916)) (.mul (.mul .one (.atom entry1341)) (.atom entry916))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry943)) (.mul (.mul .one (.atom entry1341)) (.atom entry943))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry979)) (.mul (.mul .one (.atom entry1341)) (.atom entry979))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry991)) (.mul (.mul .one (.atom entry1341)) (.atom entry991))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry899)) (.mul (.mul .one (.atom entry1341)) (.atom entry899))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry887)) (.mul (.mul .one (.atom entry1341)) (.atom entry887))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry1004)) (.mul expr2301 (.atom entry1004))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry1004)) (.mul expr2307 (.atom entry1004))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry957)) (.mul expr2301 (.atom entry957))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry957)) (.mul expr2307 (.atom entry957))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry979)) (.mul expr2301 (.atom entry979))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry979)) (.mul expr2307 (.atom entry979))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry931)) (.mul expr2301 (.atom entry931))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry931)) (.mul expr2307 (.atom entry931))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry911)) (.mul (.mul .one (.atom entry1341)) (.atom entry911))) (.nat 2)), (.div (.add expr6230 expr6230) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry1004)) (.mul (.mul .one (.atom entry1342)) (.atom entry1004))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry957)) (.mul (.mul .one (.atom entry1342)) (.atom entry957))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry931)) (.mul (.mul .one (.atom entry1342)) (.atom entry931))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry916)) (.mul (.mul .one (.atom entry1342)) (.atom entry916))) (.nat 2))]
def expr6309 : Term Entry := (.mul expr2427 (.atom entry1004))

#print axioms expr6309
end Erdos1020.Slice.Traces.Moments.Code
