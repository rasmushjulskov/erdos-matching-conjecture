import Erdos1020General.CodeRows04

/-! Ordered expressions in the equations and lower triangles. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def baseBlocks784 : List (Term Entry) := [
  expr2777, (.div (.add expr3541 expr3541) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1143)) (.mul (.mul .one .one) (.atom entry1101))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1140)) (.mul (.mul .one .one) (.atom entry1075))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1138)) (.mul (.mul .one .one) (.atom entry1060))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1137)) (.mul (.mul .one .one) (.atom entry1055))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1139)) (.mul (.mul .one .one) (.atom entry1072))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1141)) (.mul (.mul .one .one) (.atom entry1087))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1142)) (.mul (.mul .one .one) (.atom entry1099))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1145)) (.mul (.mul .one .one) (.atom entry1123))) (.nat 2)),
  (.div (.add (.mul (.mul .one .one) (.atom entry1144)) (.mul (.mul .one .one) (.atom entry1120))) (.nat 2)), (.div (.add (.mul (.mul .one .one) (.atom entry1146)) (.mul (.mul .one .one) (.atom entry1135))) (.nat 2)),
  (.div (.add expr3605 expr3605) (.nat 2)), expr2780,
  expr2784, expr2788,
  expr2792, expr3205,
  (.div (.add expr3609 expr3609) (.nat 2)), expr2796,
  (.div (.add expr3613 expr3613) (.nat 2)), expr2800,
  expr3619, expr2804]
def expr3621 : Term Entry := (.mul (.mul .one .one) (.atom entry1043))
def expr3625 : Term Entry := (.mul (.mul .one .one) (.atom entry1019))
def expr3629 : Term Entry := (.mul (.mul .one .one) (.atom entry1022))
def expr3633 : Term Entry := (.mul (.mul .one .one) (.atom entry1026))
def expr3637 : Term Entry := (.mul (.mul .one .one) (.atom entry1029))
def expr3641 : Term Entry := (.mul (.mul .one .one) (.atom entry621))
def expr3643 : Term Entry := (.div (.add expr3641 expr3641) (.nat 2))
def expr3645 : Term Entry := (.mul (.mul .one .one) (.atom entry574))
def expr3647 : Term Entry := (.div (.add expr3645 expr3645) (.nat 2))
def expr3649 : Term Entry := (.mul (.mul .one .one) (.atom entry548))
def expr3651 : Term Entry := (.div (.add expr3649 expr3649) (.nat 2))
def expr3653 : Term Entry := (.mul (.mul .one .one) (.atom entry533))
def expr3655 : Term Entry := (.div (.add expr3653 expr3653) (.nat 2))
def expr3657 : Term Entry := (.mul (.mul .one .one) (.atom entry528))
def expr3659 : Term Entry := (.div (.add expr3657 expr3657) (.nat 2))
def baseBlocks808 : List (Term Entry) := [
  (.div (.add expr3621 expr3621) (.nat 2)), expr2807,
  expr2811, expr2815,
  expr2819, expr2823,
  expr3209, (.div (.add expr3625 expr3625) (.nat 2)),
  expr2827, (.div (.add expr3629 expr3629) (.nat 2)),
  expr2831, (.div (.add expr3633 expr3633) (.nat 2)),
  expr2835, (.div (.add expr3637 expr3637) (.nat 2)),
  expr2841, expr2845,
  expr3643, expr3647,
  expr3651, expr3651,
  expr3655, expr3659,
  expr3655, expr3659]
def expr3661 : Term Entry := (.mul (.mul .one .one) (.atom entry523))
def expr3663 : Term Entry := (.div (.add expr3661 expr3661) (.nat 2))
def expr3665 : Term Entry := (.mul (.mul .one .one) (.atom entry520))
def expr3667 : Term Entry := (.div (.add expr3665 expr3665) (.nat 2))
def expr3669 : Term Entry := (.mul (.mul .one .one) (.atom entry560))
def expr3671 : Term Entry := (.div (.add expr3669 expr3669) (.nat 2))
def expr3675 : Term Entry := (.mul (.mul .one .one) (.atom entry545))
def expr3677 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry555)) expr3675) (.nat 2))
def expr3681 : Term Entry := (.mul (.mul .one .one) (.atom entry530))
def expr3683 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry552)) expr3681) (.nat 2))
def expr3687 : Term Entry := (.mul (.mul .one .one) (.atom entry525))
def expr3689 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry550)) expr3687) (.nat 2))
def expr3691 : Term Entry := (.mul (.mul .one .one) (.atom entry553))
def expr3693 : Term Entry := (.div (.add expr3691 expr3691) (.nat 2))
def expr3695 : Term Entry := (.mul (.mul .one .one) (.atom entry596))
def expr3697 : Term Entry := (.div (.add expr3695 expr3695) (.nat 2))
def expr3701 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry581)) expr3669) (.nat 2))
def expr3705 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry578)) expr3675) (.nat 2))
def expr3709 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry576)) expr3681) (.nat 2))
def expr3713 : Term Entry := (.mul (.mul .one .one) (.atom entry557))
def expr3715 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry579)) expr3713) (.nat 2))
def expr3717 : Term Entry := (.mul (.mul .one .one) (.atom entry593))
def expr3719 : Term Entry := (.div (.add expr3717 expr3717) (.nat 2))
def expr3721 : Term Entry := (.mul (.mul .one .one) (.atom entry608))
def expr3723 : Term Entry := (.div (.add expr3721 expr3721) (.nat 2))
def expr3727 : Term Entry := (.mul (.mul .one .one) (.atom entry572))
def expr3729 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry603)) expr3727) (.nat 2))
def expr3733 : Term Entry := (.mul (.mul .one .one) (.atom entry546))
def expr3735 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry600)) expr3733) (.nat 2))
def expr3739 : Term Entry := (.mul (.mul .one .one) (.atom entry531))
def expr3741 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry598)) expr3739) (.nat 2))
def expr3747 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry601)) (.mul (.mul .one .one) (.atom entry558))) (.nat 2))
def expr3753 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry605)) (.mul (.mul .one .one) (.atom entry594))) (.nat 2))
def expr3755 : Term Entry := (.mul (.mul .one .one) (.atom entry606))
def expr3757 : Term Entry := (.div (.add expr3755 expr3755) (.nat 2))
def expr3759 : Term Entry := (.mul (.mul .one .one) (.atom entry516))
def expr3761 : Term Entry := (.div (.add expr3759 expr3759) (.nat 2))
def expr3763 : Term Entry := (.mul (.mul .one .one) (.atom entry511))
def expr3765 : Term Entry := (.div (.add expr3763 expr3763) (.nat 2))
def expr3767 : Term Entry := (.mul (.mul .one .one) (.atom entry508))
def expr3769 : Term Entry := (.div (.add expr3767 expr3767) (.nat 2))
def expr3771 : Term Entry := (.mul (.mul .one .one) (.atom entry506))
def expr3773 : Term Entry := (.div (.add expr3771 expr3771) (.nat 2))
def baseBlocks832 : List (Term Entry) := [
  expr3663, expr3667,
  expr3671, expr3677,
  expr3683, expr3689,
  expr3693, expr3697,
  expr3701, expr3705,
  expr3709, expr3715,
  expr3719, expr3723,
  expr3729, expr3735,
  expr3741, expr3747,
  expr3753, expr3757,
  expr3761, expr3765,
  expr3769, expr3773]
def expr3775 : Term Entry := (.mul (.mul .one .one) (.atom entry509))
def expr3777 : Term Entry := (.div (.add expr3775 expr3775) (.nat 2))
def expr3779 : Term Entry := (.mul (.mul .one .one) (.atom entry513))
def expr3781 : Term Entry := (.div (.add expr3779 expr3779) (.nat 2))
def expr3783 : Term Entry := (.mul (.mul .one .one) (.atom entry514))
def expr3785 : Term Entry := (.div (.add expr3783 expr3783) (.nat 2))
def expr3787 : Term Entry := (.mul (.mul .one .one) (.atom entry625))
def expr3789 : Term Entry := (.div (.add expr3787 expr3787) (.nat 2))
def expr3791 : Term Entry := (.mul (.mul .one .one) (.atom entry504))
def expr3793 : Term Entry := (.div (.add expr3791 expr3791) (.nat 2))
def expr3795 : Term Entry := (.mul (.mul .one .one) (.atom entry499))
def expr3797 : Term Entry := (.div (.add expr3795 expr3795) (.nat 2))
def expr3799 : Term Entry := (.mul (.mul .one .one) (.atom entry496))
def expr3801 : Term Entry := (.div (.add expr3799 expr3799) (.nat 2))
def expr3803 : Term Entry := (.mul (.mul .one .one) (.atom entry494))
def expr3805 : Term Entry := (.div (.add expr3803 expr3803) (.nat 2))
def expr3807 : Term Entry := (.mul (.mul .one .one) (.atom entry497))
def expr3809 : Term Entry := (.div (.add expr3807 expr3807) (.nat 2))
def expr3811 : Term Entry := (.mul (.mul .one .one) (.atom entry501))
def expr3813 : Term Entry := (.div (.add expr3811 expr3811) (.nat 2))
def expr3815 : Term Entry := (.mul (.mul .one .one) (.atom entry502))
def expr3817 : Term Entry := (.div (.add expr3815 expr3815) (.nat 2))
def expr3823 : Term Entry := (.div (.add (.mul (.mul .one .one) (.atom entry623)) (.mul (.mul .one .one) (.atom entry624))) (.nat 2))
def expr3825 : Term Entry := (.mul (.mul .one .one) (.atom entry622))
def expr3827 : Term Entry := (.div (.add expr3825 expr3825) (.nat 2))
def expr3835 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry574)) (.mul (.mul .one (.atom entry416)) (.atom entry574))) (.nat 2))
def expr3839 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry548)) (.mul (.mul .one (.atom entry416)) (.atom entry548))) (.nat 2))
def expr3843 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry533)) (.mul (.mul .one (.atom entry416)) (.atom entry533))) (.nat 2))
def expr3844 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry560))
def expr3845 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry560))
def expr3851 : Term Entry := (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry596)) (.mul (.mul .one (.atom entry416)) (.atom entry596))) (.nat 2))
def baseBlocks856 : List (Term Entry) := [
  expr3777, expr3781,
  expr3785, expr3789,
  expr3793, expr3797,
  expr3801, expr3805,
  expr3809, expr3813,
  expr3817, expr3823,
  expr3827, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry621)) (.mul (.mul .one (.atom entry416)) (.atom entry621))) (.nat 2)),
  expr3835, expr3839,
  expr3843, (.div (.add expr3844 expr3845) (.nat 2)),
  expr3851, (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry608)) (.mul (.mul .one (.atom entry416)) (.atom entry608))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry516)) (.mul (.mul .one (.atom entry416)) (.atom entry516))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry504)) (.mul (.mul .one (.atom entry416)) (.atom entry504))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry621)) (.mul expr1899 (.atom entry621))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry621)) (.mul (.mul .one (.atom entry1358)) (.atom entry621))) (.nat 2))]
def expr3874 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry574)) (.mul (.mul .one (.atom entry1358)) (.atom entry574))) (.nat 2))
def expr3878 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry548)) (.mul (.mul .one (.atom entry1358)) (.atom entry548))) (.nat 2))
def expr3882 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry533)) (.mul (.mul .one (.atom entry1358)) (.atom entry533))) (.nat 2))
def expr3883 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry560))
def expr3884 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry560))
def expr3890 : Term Entry := (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry596)) (.mul (.mul .one (.atom entry1358)) (.atom entry596))) (.nat 2))
def expr3910 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry528))
def expr3911 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry528))
def expr3913 : Term Entry := (.div (.add expr3910 expr3911) (.nat 2))
def expr3914 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry545))
def expr3942 : Term Entry := (.div (.add (.mul expr1899 (.atom entry548)) (.mul expr1899 (.atom entry548))) (.nat 2))
def baseBlocks880 : List (Term Entry) := [
  expr3874, expr3878,
  expr3882, (.div (.add expr3883 expr3884) (.nat 2)),
  expr3890, (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry608)) (.mul (.mul .one (.atom entry1358)) (.atom entry608))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry516)) (.mul (.mul .one (.atom entry1358)) (.atom entry516))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry504)) (.mul (.mul .one (.atom entry1358)) (.atom entry504))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry621)) (.mul expr1943 (.atom entry621))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry621)) (.mul expr1947 (.atom entry621))) (.nat 2)),
  expr3835, expr3839,
  expr3843, expr3913,
  (.div (.add expr3914 (.mul (.mul .one (.atom entry416)) (.atom entry555))) (.nat 2)), (.div (.add expr3844 (.mul (.mul .one (.atom entry416)) (.atom entry581))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry572)) (.mul (.mul .one (.atom entry416)) (.atom entry603))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry511)) (.mul (.mul .one (.atom entry416)) (.atom entry511))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry499)) (.mul (.mul .one (.atom entry416)) (.atom entry499))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry574)) (.mul expr1899 (.atom entry574))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry574)) (.mul expr1941 (.atom entry574))) (.nat 2)), expr3942,
  expr3874, expr3878]
def expr3943 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry528))
def expr3944 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry528))
def expr3946 : Term Entry := (.div (.add expr3943 expr3944) (.nat 2))
def expr3947 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry545))
def expr3974 : Term Entry := (.div (.add (.mul expr1941 (.atom entry548)) (.mul expr1943 (.atom entry548))) (.nat 2))
def expr3977 : Term Entry := (.div (.add (.mul expr1947 (.atom entry548)) (.mul expr1947 (.atom entry548))) (.nat 2))
def baseBlocks904 : List (Term Entry) := [
  expr3882, expr3946,
  (.div (.add expr3947 (.mul (.mul .one (.atom entry1358)) (.atom entry555))) (.nat 2)), (.div (.add expr3883 (.mul (.mul .one (.atom entry1358)) (.atom entry581))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry572)) (.mul (.mul .one (.atom entry1358)) (.atom entry603))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry511)) (.mul (.mul .one (.atom entry1358)) (.atom entry511))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry499)) (.mul (.mul .one (.atom entry1358)) (.atom entry499))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry574)) (.mul expr1943 (.atom entry574))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry574)) (.mul expr1947 (.atom entry574))) (.nat 2)), expr3974,
  expr3977, expr3851,
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry581)) expr3845) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry578)) (.mul (.mul .one (.atom entry416)) (.atom entry545))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry576)) (.mul (.mul .one (.atom entry416)) (.atom entry530))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry579)) (.mul (.mul .one (.atom entry416)) (.atom entry557))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry593)) (.mul (.mul .one (.atom entry416)) (.atom entry593))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry594)) (.mul (.mul .one (.atom entry416)) (.atom entry605))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry513)) (.mul (.mul .one (.atom entry416)) (.atom entry513))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry501)) (.mul (.mul .one (.atom entry416)) (.atom entry501))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry596)) (.mul expr1899 (.atom entry596))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry596)) (.mul expr1941 (.atom entry596))) (.nat 2)),
  (.div (.add (.mul expr1899 (.atom entry581)) (.mul expr1899 (.atom entry560))) (.nat 2)), (.div (.add (.mul expr1943 (.atom entry581)) (.mul expr1941 (.atom entry560))) (.nat 2))]
def expr4078 : Term Entry := (.mul (.mul (.atom entry416) .one) (.atom entry523))
def expr4079 : Term Entry := (.mul (.mul .one (.atom entry416)) (.atom entry523))
def baseBlocks928 : List (Term Entry) := [
  (.div (.add (.mul expr1899 (.atom entry593)) (.mul expr1899 (.atom entry593))) (.nat 2)), expr3890,
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry581)) expr3884) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry578)) (.mul (.mul .one (.atom entry1358)) (.atom entry545))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry576)) (.mul (.mul .one (.atom entry1358)) (.atom entry530))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry579)) (.mul (.mul .one (.atom entry1358)) (.atom entry557))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry593)) (.mul (.mul .one (.atom entry1358)) (.atom entry593))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry594)) (.mul (.mul .one (.atom entry1358)) (.atom entry605))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry513)) (.mul (.mul .one (.atom entry1358)) (.atom entry513))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry501)) (.mul (.mul .one (.atom entry1358)) (.atom entry501))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry596)) (.mul expr1943 (.atom entry596))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry596)) (.mul expr1947 (.atom entry596))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry581)) (.mul expr1943 (.atom entry560))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry581)) (.mul expr1947 (.atom entry560))) (.nat 2)),
  (.div (.add (.mul expr1941 (.atom entry593)) (.mul expr1943 (.atom entry593))) (.nat 2)), (.div (.add (.mul expr1947 (.atom entry593)) (.mul expr1947 (.atom entry593))) (.nat 2)),
  expr3839, expr3843,
  expr3913, (.div (.add expr4078 expr4079) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry530)) (.mul (.mul .one (.atom entry416)) (.atom entry552))) (.nat 2)), (.div (.add expr3914 (.mul (.mul .one (.atom entry416)) (.atom entry578))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry546)) (.mul (.mul .one (.atom entry416)) (.atom entry600))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry508)) (.mul (.mul .one (.atom entry416)) (.atom entry508))) (.nat 2))]
def expr4121 : Term Entry := (.mul (.mul (.atom entry1358) .one) (.atom entry523))
def expr4122 : Term Entry := (.mul (.mul .one (.atom entry1358)) (.atom entry523))
def baseBlocks952 : List (Term Entry) := [
  (.div (.add (.mul (.mul (.atom entry416) .one) (.atom entry496)) (.mul (.mul .one (.atom entry416)) (.atom entry496))) (.nat 2)), expr3942,
  (.div (.add (.mul expr1943 (.atom entry548)) (.mul expr1941 (.atom entry548))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry533)) (.mul expr1899 (.atom entry533))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry533)) (.mul expr1941 (.atom entry533))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry545)) (.mul expr1899 (.atom entry578))) (.nat 2)),
  (.div (.add (.mul expr1943 (.atom entry545)) (.mul expr1941 (.atom entry578))) (.nat 2)), (.div (.add (.mul expr1899 (.atom entry528)) (.mul expr1899 (.atom entry528))) (.nat 2)),
  expr3878, expr3882,
  expr3946, (.div (.add expr4121 expr4122) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry530)) (.mul (.mul .one (.atom entry1358)) (.atom entry552))) (.nat 2)), (.div (.add expr3947 (.mul (.mul .one (.atom entry1358)) (.atom entry578))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry546)) (.mul (.mul .one (.atom entry1358)) (.atom entry600))) (.nat 2)), (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry508)) (.mul (.mul .one (.atom entry1358)) (.atom entry508))) (.nat 2)),
  (.div (.add (.mul (.mul (.atom entry1358) .one) (.atom entry496)) (.mul (.mul .one (.atom entry1358)) (.atom entry496))) (.nat 2)), expr3974,
  expr3977, (.div (.add (.mul expr1941 (.atom entry533)) (.mul expr1943 (.atom entry533))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry533)) (.mul expr1947 (.atom entry533))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry545)) (.mul expr1943 (.atom entry578))) (.nat 2)),
  (.div (.add (.mul expr1947 (.atom entry545)) (.mul expr1947 (.atom entry578))) (.nat 2)), (.div (.add (.mul expr1941 (.atom entry528)) (.mul expr1943 (.atom entry528))) (.nat 2))]
def expr4165 : Term Entry := (.mul (.mul .one .one) (.atom entry518))
def expr4167 : Term Entry := (.div (.add expr4165 expr4165) (.nat 2))
def expr4169 : Term Entry := (.mul (.mul .one .one) (.atom entry521))
def expr4171 : Term Entry := (.mul (.mul .one .one) (.atom entry549))
def expr4175 : Term Entry := (.mul (.mul .one .one) (.atom entry575))
def expr4179 : Term Entry := (.mul (.mul .one .one) (.atom entry526))
def expr4181 : Term Entry := (.mul (.mul .one .one) (.atom entry597))
def expr4185 : Term Entry := (.mul (.mul .one .one) (.atom entry505))

#print axioms expr4185
end Erdos1020.Slice.Traces.Moments.Code
