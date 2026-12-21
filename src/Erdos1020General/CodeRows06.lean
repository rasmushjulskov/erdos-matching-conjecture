import Erdos1020General.CodeRows05

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def expr4187 : Term Entry := (.div (.add expr4185 expr4185) (.nat 2))
def expr4189 : Term Entry := (.mul (.mul .one .one) (.atom entry493))
def expr4191 : Term Entry := (.div (.add expr4189 expr4189) (.nat 2))
def expr4217 : Term Entry := (.mul (.mul .one .one) (.atom entry517))
def expr4219 : Term Entry := (.div (.add expr4217 expr4217) (.nat 2))
def baseBlocks976 : List (Term Entry) := [
  (.div (.add (.mul expr1947 (.atom entry528)) (.mul expr1947 (.atom entry528))) (.nat 2)), expr3659,
  expr3663, expr3667,
  expr4167, (.div (.add expr4169 expr4171) (.nat 2)),
  (.div (.add expr3687 expr4175) (.nat 2)), (.div (.add expr4179 expr4181) (.nat 2)),
  expr4187, expr4191,
  (.div (.add expr3911 expr3910) (.nat 2)), (.div (.add expr3944 expr3943) (.nat 2)),
  (.div (.add expr4079 expr4078) (.nat 2)), (.div (.add expr4122 expr4121) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry525)) (.mul (.mul (.atom entry416) .one) (.atom entry575))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry525)) (.mul (.mul (.atom entry1358) .one) (.atom entry575))) (.nat 2)),
  (.div (.add (.mul (.mul .one (.atom entry416)) (.atom entry520)) (.mul (.mul (.atom entry416) .one) (.atom entry520))) (.nat 2)), (.div (.add (.mul (.mul .one (.atom entry1358)) (.atom entry520)) (.mul (.mul (.atom entry1358) .one) (.atom entry520))) (.nat 2)),
  expr4219, (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry621)) (.mul (.mul .one (.atom entry1341)) (.atom entry621))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry574)) (.mul (.mul .one (.atom entry1341)) (.atom entry574))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry548)) (.mul (.mul .one (.atom entry1341)) (.atom entry548))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry533)) (.mul (.mul .one (.atom entry1341)) (.atom entry533))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry560)) (.mul (.mul .one (.atom entry1341)) (.atom entry560))) (.nat 2))]
def baseBlocks1000 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry596)) (.mul (.mul .one (.atom entry1341)) (.atom entry596))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry608)) (.mul (.mul .one (.atom entry1341)) (.atom entry608))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry516)) (.mul (.mul .one (.atom entry1341)) (.atom entry516))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry504)) (.mul (.mul .one (.atom entry1341)) (.atom entry504))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry621)) (.mul expr2301 (.atom entry621))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry621)) (.mul expr2307 (.atom entry621))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry574)) (.mul expr2301 (.atom entry574))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry574)) (.mul expr2307 (.atom entry574))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry596)) (.mul expr2301 (.atom entry596))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry596)) (.mul expr2307 (.atom entry596))) (.nat 2)),
  (.div (.add (.mul expr2299 (.atom entry548)) (.mul expr2301 (.atom entry548))) (.nat 2)), (.div (.add (.mul expr2305 (.atom entry548)) (.mul expr2307 (.atom entry548))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1341) .one) (.atom entry528)) (.mul (.mul .one (.atom entry1341)) (.atom entry528))) (.nat 2)), (.div (.add (.mul expr2339 (.atom entry621)) (.mul expr2339 (.atom entry621))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry621)) (.mul (.mul .one (.atom entry1342)) (.atom entry621))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry574)) (.mul (.mul .one (.atom entry1342)) (.atom entry574))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry548)) (.mul (.mul .one (.atom entry1342)) (.atom entry548))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry533)) (.mul (.mul .one (.atom entry1342)) (.atom entry533))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry560)) (.mul (.mul .one (.atom entry1342)) (.atom entry560))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry596)) (.mul (.mul .one (.atom entry1342)) (.atom entry596))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry608)) (.mul (.mul .one (.atom entry1342)) (.atom entry608))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry516)) (.mul (.mul .one (.atom entry1342)) (.atom entry516))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry504)) (.mul (.mul .one (.atom entry1342)) (.atom entry504))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry621)) (.mul expr2383 (.atom entry621))) (.nat 2))]
def baseBlocks1024 : List (Term Entry) := [
  (.div (.add (.mul expr2387 (.atom entry621)) (.mul expr2389 (.atom entry621))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry574)) (.mul expr2383 (.atom entry574))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry574)) (.mul expr2389 (.atom entry574))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry596)) (.mul expr2383 (.atom entry596))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry596)) (.mul expr2389 (.atom entry596))) (.nat 2)), (.div (.add (.mul expr2381 (.atom entry548)) (.mul expr2383 (.atom entry548))) (.nat 2)),
  (.div (.add (.mul expr2387 (.atom entry548)) (.mul expr2389 (.atom entry548))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1342) .one) (.atom entry528)) (.mul (.mul .one (.atom entry1342)) (.atom entry528))) (.nat 2)),
  (.div (.add (.mul expr2421 (.atom entry621)) (.mul expr2423 (.atom entry621))) (.nat 2)), (.div (.add (.mul expr2427 (.atom entry621)) (.mul expr2427 (.atom entry621))) (.nat 2)),
  expr3643, expr3647,
  expr3651, expr3651,
  expr3655, expr3659,
  expr3655, expr3659,
  expr3663, expr3667,
  expr3659, expr3663,
  expr3667, expr4167]
def expr4395 : Term Entry := (.mul (.mul .one .one) (.atom entry536))
def expr4439 : Term Entry := (.mul (.mul .one .one) (.atom entry566))
def baseBlocks1048 : List (Term Entry) := [
  expr4219, (.div (.add expr3675 expr3675) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry540)) expr3681) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry537)) expr3687) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry535)) expr4169) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry534)) (.mul (.mul .one .one) (.atom entry519))) (.nat 2)),
  (.div (.add expr4395 expr4395) (.nat 2)), expr3671,
  expr3677, expr3683,
  expr3689, (.div (.add expr4171 expr4169) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry551)) (.mul (.mul .one .one) (.atom entry538))) (.nat 2)), expr3693,
  (.div (.add expr3727 expr3727) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry567)) expr3733) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry564)) expr3739) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry562)) expr4179) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry561)) (.mul (.mul .one .one) (.atom entry522))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry563)) (.mul (.mul .one .one) (.atom entry539))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry565)) (.mul (.mul .one .one) (.atom entry554))) (.nat 2)), (.div (.add expr4439 expr4439) (.nat 2)),
  expr3697, expr3701]
def expr4447 : Term Entry := (.mul (.mul .one .one) (.atom entry542))
def expr4495 : Term Entry := (.mul (.mul .one .one) (.atom entry590))
def expr4499 : Term Entry := (.mul (.mul .one .one) (.atom entry589))
def baseBlocks1072 : List (Term Entry) := [
  expr3705, expr3709,
  (.div (.add expr4175 expr3687) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry577)) expr4447) (.nat 2)),
  expr3715, (.div (.add (.mul (.mul .one .one) (.atom entry580)) (.mul (.mul .one .one) (.atom entry569))) (.nat 2)),
  expr3719, expr3719,
  (.div (.add (.mul (.mul .one .one) (.atom entry588)) expr3713) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry585)) expr4447) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry583)) (.mul (.mul .one .one) (.atom entry529))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry582)) (.mul (.mul .one .one) (.atom entry524))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry584)) (.mul (.mul .one .one) (.atom entry541))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry586)) (.mul (.mul .one .one) (.atom entry556))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry587)) (.mul (.mul .one .one) (.atom entry568))) (.nat 2)), (.div (.add expr4495 expr4495) (.nat 2)),
  (.div (.add expr4499 expr4499) (.nat 2)), expr3723,
  expr3729, expr3735,
  expr3741, (.div (.add expr4181 expr4179) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry599)) (.mul (.mul .one .one) (.atom entry543))) (.nat 2)), expr3747]
def expr4523 : Term Entry := (.mul (.mul .one .one) (.atom entry620))
def expr4587 : Term Entry := (.mul (.mul .one .one) (.atom entry619))
def expr4591 : Term Entry := (.mul (.mul .one .one) (.atom entry507))
def expr4595 : Term Entry := (.mul (.mul .one .one) (.atom entry510))
def baseBlocks1096 : List (Term Entry) := [
  (.div (.add (.mul (.mul .one .one) (.atom entry602)) (.mul (.mul .one .one) (.atom entry570))) (.nat 2)), expr3753,
  (.div (.add (.mul (.mul .one .one) (.atom entry604)) (.mul (.mul .one .one) (.atom entry591))) (.nat 2)), expr3757,
  (.div (.add expr4523 expr4523) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry615)) (.mul (.mul .one .one) (.atom entry573))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry612)) (.mul (.mul .one .one) (.atom entry547))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry610)) (.mul (.mul .one .one) (.atom entry532))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry609)) (.mul (.mul .one .one) (.atom entry527))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry611)) (.mul (.mul .one .one) (.atom entry544))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry613)) (.mul (.mul .one .one) (.atom entry559))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry614)) (.mul (.mul .one .one) (.atom entry571))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry617)) (.mul (.mul .one .one) (.atom entry595))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry616)) (.mul (.mul .one .one) (.atom entry592))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry618)) (.mul (.mul .one .one) (.atom entry607))) (.nat 2)), (.div (.add expr4587 expr4587) (.nat 2)),
  expr3761, expr3765,
  expr3769, expr3773,
  expr4187, (.div (.add expr4591 expr4591) (.nat 2)),
  expr3777, (.div (.add expr4595 expr4595) (.nat 2))]
def expr4599 : Term Entry := (.mul (.mul .one .one) (.atom entry512))
def expr4603 : Term Entry := (.mul (.mul .one .one) (.atom entry515))
def expr4607 : Term Entry := (.mul (.mul .one .one) (.atom entry495))
def expr4611 : Term Entry := (.mul (.mul .one .one) (.atom entry498))
def expr4615 : Term Entry := (.mul (.mul .one .one) (.atom entry500))
def expr4619 : Term Entry := (.mul (.mul .one .one) (.atom entry503))
def expr4622 : Term Entry := (.mul (.mul .one .one) (.atom entry863))
def expr4624 : Term Entry := (.div (.add expr4622 expr4622) (.nat 2))
def expr4625 : Term Entry := (.mul (.mul .one .one) (.atom entry808))
def expr4627 : Term Entry := (.div (.add expr4625 expr4625) (.nat 2))
def expr4628 : Term Entry := (.mul (.mul .one .one) (.atom entry777))
def expr4630 : Term Entry := (.div (.add expr4628 expr4628) (.nat 2))
def expr4631 : Term Entry := (.mul (.mul .one .one) (.atom entry759))
def expr4633 : Term Entry := (.div (.add expr4631 expr4631) (.nat 2))
def baseBlocks1120 : List (Term Entry) := [
  expr3781, (.div (.add expr4599 expr4599) (.nat 2)),
  expr3785, (.div (.add expr4603 expr4603) (.nat 2)),
  expr3789, expr3793,
  expr3797, expr3801,
  expr3805, expr4191,
  (.div (.add expr4607 expr4607) (.nat 2)), expr3809,
  (.div (.add expr4611 expr4611) (.nat 2)), expr3813,
  (.div (.add expr4615 expr4615) (.nat 2)), expr3817,
  (.div (.add expr4619 expr4619) (.nat 2)), expr3823,
  expr3827, expr4624,
  expr4627, expr4630,
  expr4630, expr4633]
def expr4634 : Term Entry := (.mul (.mul .one .one) (.atom entry752))
def expr4636 : Term Entry := (.div (.add expr4634 expr4634) (.nat 2))
def expr4638 : Term Entry := (.mul (.mul .one .one) (.atom entry747))
def expr4640 : Term Entry := (.div (.add expr4638 expr4638) (.nat 2))
def expr4642 : Term Entry := (.mul (.mul .one .one) (.atom entry744))
def expr4644 : Term Entry := (.div (.add expr4642 expr4642) (.nat 2))
def expr4645 : Term Entry := (.mul (.mul .one .one) (.atom entry791))
def expr4647 : Term Entry := (.div (.add expr4645 expr4645) (.nat 2))
def expr4649 : Term Entry := (.mul (.mul .one .one) (.atom entry771))
def expr4651 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry784)) expr4649) (.nat 2))
def expr4655 : Term Entry := (.mul (.mul .one .one) (.atom entry755))
def expr4657 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry781)) expr4655) (.nat 2))
def expr4661 : Term Entry := (.mul (.mul .one .one) (.atom entry749))
def expr4663 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry779)) expr4661) (.nat 2))
def expr4665 : Term Entry := (.mul (.mul .one .one) (.atom entry782))
def expr4667 : Term Entry := (.div (.add expr4665 expr4665) (.nat 2))
def expr4668 : Term Entry := (.mul (.mul .one .one) (.atom entry833))
def expr4670 : Term Entry := (.div (.add expr4668 expr4668) (.nat 2))
def expr4671 : Term Entry := (.mul (.mul .one .one) (.atom entry815))
def expr4673 : Term Entry := (.div (.add expr4671 expr4645) (.nat 2))
def expr4674 : Term Entry := (.mul (.mul .one .one) (.atom entry812))
def expr4676 : Term Entry := (.div (.add expr4674 expr4649) (.nat 2))
def expr4680 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry810)) expr4655) (.nat 2))
def expr4684 : Term Entry := (.mul (.mul .one .one) (.atom entry787))
def expr4686 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry813)) expr4684) (.nat 2))
def expr4687 : Term Entry := (.mul (.mul .one .one) (.atom entry827))
def expr4689 : Term Entry := (.div (.add expr4687 expr4687) (.nat 2))
def expr4690 : Term Entry := (.mul (.mul .one .one) (.atom entry846))
def expr4692 : Term Entry := (.div (.add expr4690 expr4690) (.nat 2))
def expr4694 : Term Entry := (.mul (.mul .one .one) (.atom entry803))
def expr4696 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry840)) expr4694) (.nat 2))
def expr4698 : Term Entry := (.mul (.mul .one .one) (.atom entry773))
def expr4700 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry837)) expr4698) (.nat 2))
def expr4704 : Term Entry := (.mul (.mul .one .one) (.atom entry756))
def expr4706 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry835)) expr4704) (.nat 2))
def expr4712 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry838)) (.mul (.mul .one .one) (.atom entry788))) (.nat 2))
def expr4716 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry842)) (.mul (.mul .one .one) (.atom entry829))) (.nat 2))
def expr4718 : Term Entry := (.mul (.mul .one .one) (.atom entry843))
def expr4720 : Term Entry := (.div (.add expr4718 expr4718) (.nat 2))
def expr4721 : Term Entry := (.mul (.mul .one .one) (.atom entry725))
def expr4723 : Term Entry := (.div (.add expr4721 expr4721) (.nat 2))
def baseBlocks1144 : List (Term Entry) := [
  expr4636, expr4633,
  expr4636, expr4640,
  expr4644, expr4647,
  expr4651, expr4657,
  expr4663, expr4667,
  expr4670, expr4673,
  expr4676, expr4680,
  expr4686, expr4689,
  expr4692, expr4696,
  expr4700, expr4706,
  expr4712, expr4716,
  expr4720, expr4723]
def expr4724 : Term Entry := (.mul (.mul .one .one) (.atom entry718))
def expr4726 : Term Entry := (.div (.add expr4724 expr4724) (.nat 2))
def expr4727 : Term Entry := (.mul (.mul .one .one) (.atom entry715))
def expr4729 : Term Entry := (.div (.add expr4727 expr4727) (.nat 2))
def expr4730 : Term Entry := (.mul (.mul .one .one) (.atom entry713))
def expr4732 : Term Entry := (.div (.add expr4730 expr4730) (.nat 2))
def expr4733 : Term Entry := (.mul (.mul .one .one) (.atom entry716))
def expr4735 : Term Entry := (.div (.add expr4733 expr4733) (.nat 2))
def expr4736 : Term Entry := (.mul (.mul .one .one) (.atom entry722))
def expr4738 : Term Entry := (.div (.add expr4736 expr4736) (.nat 2))
def expr4739 : Term Entry := (.mul (.mul .one .one) (.atom entry723))
def expr4741 : Term Entry := (.div (.add expr4739 expr4739) (.nat 2))
def expr4743 : Term Entry := (.mul (.mul .one .one) (.atom entry867))
def expr4745 : Term Entry := (.div (.add expr4743 expr4743) (.nat 2))
def expr4747 : Term Entry := (.mul (.mul .one .one) (.atom entry711))
def expr4749 : Term Entry := (.div (.add expr4747 expr4747) (.nat 2))
def expr4751 : Term Entry := (.mul (.mul .one .one) (.atom entry704))
def expr4753 : Term Entry := (.div (.add expr4751 expr4751) (.nat 2))
def expr4755 : Term Entry := (.mul (.mul .one .one) (.atom entry701))
def expr4757 : Term Entry := (.div (.add expr4755 expr4755) (.nat 2))
def expr4759 : Term Entry := (.mul (.mul .one .one) (.atom entry699))
def expr4761 : Term Entry := (.div (.add expr4759 expr4759) (.nat 2))
def expr4763 : Term Entry := (.mul (.mul .one .one) (.atom entry702))
def expr4765 : Term Entry := (.div (.add expr4763 expr4763) (.nat 2))
def expr4767 : Term Entry := (.mul (.mul .one .one) (.atom entry708))
def expr4769 : Term Entry := (.div (.add expr4767 expr4767) (.nat 2))
def expr4771 : Term Entry := (.mul (.mul .one .one) (.atom entry709))
def expr4773 : Term Entry := (.div (.add expr4771 expr4771) (.nat 2))
def expr4779 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry865)) (.mul (.mul .one .one) (.atom entry866))) (.nat 2))
def expr4781 : Term Entry := (.mul (.mul .one .one) (.atom entry864))
def expr4783 : Term Entry := (.div (.add expr4781 expr4781) (.nat 2))
def expr4784 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry863))
def expr4785 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry863))
def expr4788 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry808))
def expr4789 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry808))
def expr4791 : Term Entry := (.div (.add expr4788 expr4789) (.nat 2))
def expr4792 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry777))
def expr4793 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry777))
def expr4795 : Term Entry := (.div (.add expr4792 expr4793) (.nat 2))
def expr4799 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry759)) (.mul (.mul .one (.atom entry416)) (.atom entry759))) (.nat 2))
def expr4800 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry791))
def expr4801 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry791))
def expr4804 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry833))
def expr4805 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry833))
def expr4807 : Term Entry := (.div (.add expr4804 expr4805) (.nat 2))
def expr4812 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry725))
def expr4813 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry725))
def baseBlocks1168 : List (Term Entry) := [
  expr4726, expr4729,
  expr4732, expr4735,
  expr4738, expr4741,
  expr4745, expr4749,
  expr4753, expr4757,
  expr4761, expr4765,
  expr4769, expr4773,
  expr4779, expr4783,
  (.div (.add expr4784 expr4785) (.nat 2)), expr4791,
  expr4795, expr4799,
  (.div (.add expr4800 expr4801) (.nat 2)), expr4807,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry846)) (.mul (.mul .one (.atom entry416)) (.atom entry846))) (.nat 2)), (.div (.add expr4812 expr4813) (.nat 2))]

#print axioms baseBlocks1168
end Erdos1020.Slice.Traces.Moments.Code
