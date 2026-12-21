import Erdos1020General.CodeLookup09

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red11251 : Term Key := (.mul .one (.mul .one (.atom Dict.k132)))
def entry755 : Entry := ⟨Dict.k132,(.mul .one red11251),fun _ _ => by code_refl⟩
def red11255 : Term Key := (.mul .one (.mul .one (.atom Dict.k136)))
def entry756 : Entry := ⟨Dict.k136,(.mul .one red11255),fun _ _ => by code_refl⟩
def red11259 : Term Key := (.mul .one (.mul .one (.atom Dict.k152)))
def entry757 : Entry := ⟨Dict.k152,(.mul .one red11259),fun _ _ => by code_refl⟩
def entry758 : Entry := ⟨Dict.k168,(.mul .one (.mul .one (.mul .one (.atom Dict.k168)))),fun _ _ => by code_refl⟩
def entry759 : Entry := ⟨Dict.k25,(.mul .one red2644),fun _ _ => by code_refl⟩
def entry760 : Entry := ⟨(.moment .h (.raw [1,1,2,1,1,1,1])),(.mul .one red11206),fun _ _ => by code_refl⟩
def entry761 : Entry := ⟨(.moment .h (.raw [1,1,2,1,1,1])),(.mul .one red11214),fun _ _ => by code_refl⟩
def entry762 : Entry := ⟨(.moment .h (.raw [1,1,2,1,1,2])),(.mul .one red11226),fun _ _ => by code_refl⟩
def entry763 : Entry := ⟨(.moment .h (.raw [1,1,2,1,1])),(.mul .one red11230),fun _ _ => by code_refl⟩
def entry764 : Entry := ⟨(.moment .h (.raw [1,1,2,1,2])),(.mul .one red11243),fun _ _ => by code_refl⟩
def entry765 : Entry := ⟨(.moment .h (.raw [1,1,2,1,3])),(.mul .one red11247),fun _ _ => by code_refl⟩
def entry766 : Entry := ⟨(.moment .h (.raw [1,1,2,1])),(.mul .one red11251),fun _ _ => by code_refl⟩
def red11268 : Term Key := (.mul .one (.mul .one (.atom Dict.k179)))
def entry767 : Entry := ⟨Dict.k179,(.mul .one red11268),fun _ _ => by code_refl⟩
def red11272 : Term Key := (.mul .one (.mul .one (.atom Dict.k141)))
def entry768 : Entry := ⟨Dict.k141,(.mul .one red11272),fun _ _ => by code_refl⟩
def red11276 : Term Key := (.mul .one (.mul .one (.atom Dict.k157)))
def entry769 : Entry := ⟨Dict.k157,(.mul .one red11276),fun _ _ => by code_refl⟩
def red11280 : Term Key := (.mul .one (.mul .one (.atom Dict.k174)))
def entry770 : Entry := ⟨Dict.k174,(.mul .one red11280),fun _ _ => by code_refl⟩
def entry771 : Entry := ⟨Dict.k26,(.mul .one red2658),fun _ _ => by code_refl⟩
def red11285 : Term Key := (.mul .one (.mul .one (.atom Dict.k184)))
def entry772 : Entry := ⟨Dict.k184,(.mul .one red11285),fun _ _ => by code_refl⟩
def entry773 : Entry := ⟨Dict.k27,(.mul .one red2672),fun _ _ => by code_refl⟩
def red11290 : Term Key := (.mul .one (.mul .one (.atom Dict.k135)))
def entry774 : Entry := ⟨Dict.k135,(.mul .one red11290),fun _ _ => by code_refl⟩
def entry775 : Entry := ⟨Dict.k151,(.mul .one (.mul .one (.mul .one (.atom Dict.k151)))),fun _ _ => by code_refl⟩
def entry776 : Entry := ⟨Dict.k167,(.mul .one (.mul .one (.mul .one (.atom Dict.k167)))),fun _ _ => by code_refl⟩
def entry777 : Entry := ⟨Dict.k22,(.mul .one red2605),fun _ _ => by code_refl⟩
def entry778 : Entry := ⟨(.moment .h (.raw [1,2,1,1,1,1])),(.mul .one red11214),fun _ _ => by code_refl⟩
def entry779 : Entry := ⟨(.moment .h (.raw [1,2,1,1,1])),(.mul .one red11230),fun _ _ => by code_refl⟩
def entry780 : Entry := ⟨(.moment .h (.raw [1,2,1,1,2])),(.mul .one red11243),fun _ _ => by code_refl⟩
def entry781 : Entry := ⟨(.moment .h (.raw [1,2,1,1])),(.mul .one red11251),fun _ _ => by code_refl⟩
def entry782 : Entry := ⟨(.moment .h (.raw [1,2,1,2])),(.mul .one red11272),fun _ _ => by code_refl⟩
def entry783 : Entry := ⟨(.moment .h (.raw [1,2,1,3])),(.mul .one red11276),fun _ _ => by code_refl⟩
def entry784 : Entry := ⟨(.moment .h (.raw [1,2,1])),(.mul .one red2658),fun _ _ => by code_refl⟩
def red11303 : Term Key := (.mul .one (.mul .one (.atom Dict.k181)))
def entry785 : Entry := ⟨Dict.k181,(.mul .one red11303),fun _ _ => by code_refl⟩
def red11307 : Term Key := (.mul .one (.mul .one (.atom Dict.k178)))
def entry786 : Entry := ⟨Dict.k178,(.mul .one red11307),fun _ _ => by code_refl⟩
def red11311 : Term Key := (.mul .one (.mul .one (.atom Dict.k138)))
def entry787 : Entry := ⟨Dict.k138,(.mul .one red11311),fun _ _ => by code_refl⟩
def red11315 : Term Key := (.mul .one (.mul .one (.atom Dict.k140)))
def entry788 : Entry := ⟨Dict.k140,(.mul .one red11315),fun _ _ => by code_refl⟩
def red11319 : Term Key := (.mul .one (.mul .one (.atom Dict.k156)))
def entry789 : Entry := ⟨Dict.k156,(.mul .one red11319),fun _ _ => by code_refl⟩
def entry790 : Entry := ⟨Dict.k173,(.mul .one (.mul .one (.mul .one (.atom Dict.k173)))),fun _ _ => by code_refl⟩
def entry791 : Entry := ⟨Dict.k23,(.mul .one red2248),fun _ _ => by code_refl⟩
def entry792 : Entry := ⟨(.moment .h (.raw [1,3,1,1,1,1])),(.mul .one red11218),fun _ _ => by code_refl⟩
def entry793 : Entry := ⟨(.moment .h (.raw [1,3,1,1,1])),(.mul .one red11234),fun _ _ => by code_refl⟩
def entry794 : Entry := ⟨(.moment .h (.raw [1,3,1,1,2])),(.mul .one red11247),fun _ _ => by code_refl⟩
def entry795 : Entry := ⟨(.moment .h (.raw [1,3,1,1])),(.mul .one red11255),fun _ _ => by code_refl⟩
def entry796 : Entry := ⟨(.moment .h (.raw [1,3,1,2])),(.mul .one red11276),fun _ _ => by code_refl⟩
def entry797 : Entry := ⟨(.moment .h (.raw [1,3,1,3])),(.mul .one red11285),fun _ _ => by code_refl⟩
def entry798 : Entry := ⟨(.moment .h (.raw [1,3,1])),(.mul .one red2672),fun _ _ => by code_refl⟩
def entry799 : Entry := ⟨(.moment .h (.raw [1,3,2,2])),(.mul .one red11307),fun _ _ => by code_refl⟩
def entry800 : Entry := ⟨(.moment .h (.raw [1,3,2])),(.mul .one red11315),fun _ _ => by code_refl⟩
def red11328 : Term Key := (.mul .one (.mul .one (.atom Dict.k160)))
def entry801 : Entry := ⟨Dict.k160,(.mul .one red11328),fun _ _ => by code_refl⟩
def red11332 : Term Key := (.mul .one (.mul .one (.atom Dict.k183)))
def entry802 : Entry := ⟨Dict.k183,(.mul .one red11332),fun _ _ => by code_refl⟩
def entry803 : Entry := ⟨Dict.k24,(.mul .one red2627),fun _ _ => by code_refl⟩
def red11335 : Term Key := (.mul .one (.mul .one (.atom Dict.k44)))
def entry804 : Entry := ⟨Dict.k44,(.mul .one red11335),fun _ _ => by code_refl⟩
def entry805 : Entry := ⟨Dict.k134,(.mul .one (.mul .one (.mul .one (.atom Dict.k134)))),fun _ _ => by code_refl⟩
def entry806 : Entry := ⟨Dict.k150,(.mul .one (.mul .one (.mul .one (.atom Dict.k150)))),fun _ _ => by code_refl⟩
def entry807 : Entry := ⟨Dict.k166,(.mul .one (.mul .one (.mul .one (.atom Dict.k166)))),fun _ _ => by code_refl⟩
def entry808 : Entry := ⟨Dict.k3,(.mul .one red2562),fun _ _ => by code_refl⟩
def entry809 : Entry := ⟨(.moment .h (.raw [2,1,1,1,1])),(.mul .one red11230),fun _ _ => by code_refl⟩
def entry810 : Entry := ⟨(.moment .h (.raw [2,1,1,1])),(.mul .one red11251),fun _ _ => by code_refl⟩
def entry811 : Entry := ⟨(.moment .h (.raw [2,1,1,2])),(.mul .one red11272),fun _ _ => by code_refl⟩
def entry812 : Entry := ⟨(.moment .h (.raw [2,1,1])),(.mul .one red2658),fun _ _ => by code_refl⟩
def entry813 : Entry := ⟨(.moment .h (.raw [2,1,2])),(.mul .one red11311),fun _ _ => by code_refl⟩
def entry814 : Entry := ⟨(.moment .h (.raw [2,1,3])),(.mul .one red11315),fun _ _ => by code_refl⟩
def entry815 : Entry := ⟨(.moment .h (.raw [2,1])),(.mul .one red2248),fun _ _ => by code_refl⟩
def entry816 : Entry := ⟨(.moment .h (.raw [2,2,1,1,1,1])),(.mul .one red11226),fun _ _ => by code_refl⟩
def entry817 : Entry := ⟨(.moment .h (.raw [2,2,1,1,1])),(.mul .one red11243),fun _ _ => by code_refl⟩
def entry818 : Entry := ⟨(.moment .h (.raw [2,2,1,1,2])),(.mul .one red11268),fun _ _ => by code_refl⟩
def entry819 : Entry := ⟨(.moment .h (.raw [2,2,1,1])),(.mul .one red11272),fun _ _ => by code_refl⟩
def entry820 : Entry := ⟨(.moment .h (.raw [2,2,1,2])),(.mul .one red11303),fun _ _ => by code_refl⟩
def entry821 : Entry := ⟨(.moment .h (.raw [2,2,1,3])),(.mul .one red11307),fun _ _ => by code_refl⟩
def entry822 : Entry := ⟨(.moment .h (.raw [2,2,1])),(.mul .one red11311),fun _ _ => by code_refl⟩
def red11352 : Term Key := (.mul .one (.mul .one (.atom Dict.k186)))
def entry823 : Entry := ⟨Dict.k186,(.mul .one red11352),fun _ _ => by code_refl⟩
def red11356 : Term Key := (.mul .one (.mul .one (.atom Dict.k142)))
def entry824 : Entry := ⟨Dict.k142,(.mul .one red11356),fun _ _ => by code_refl⟩
def red11360 : Term Key := (.mul .one (.mul .one (.atom Dict.k180)))
def entry825 : Entry := ⟨Dict.k180,(.mul .one red11360),fun _ _ => by code_refl⟩
def red11364 : Term Key := (.mul .one (.mul .one (.atom Dict.k177)))
def entry826 : Entry := ⟨Dict.k177,(.mul .one red11364),fun _ _ => by code_refl⟩
def entry827 : Entry := ⟨Dict.k34,(.mul .one red2265),fun _ _ => by code_refl⟩
def entry828 : Entry := ⟨Dict.k185,(.mul .one (.mul .one (.mul .one (.atom Dict.k185)))),fun _ _ => by code_refl⟩
def entry829 : Entry := ⟨Dict.k36,(.mul .one red2282),fun _ _ => by code_refl⟩
def red11374 : Term Key := (.mul .one (.mul .one (.atom Dict.k139)))
def entry830 : Entry := ⟨Dict.k139,(.mul .one red11374),fun _ _ => by code_refl⟩
def entry831 : Entry := ⟨Dict.k155,(.mul .one (.mul .one (.mul .one (.atom Dict.k155)))),fun _ _ => by code_refl⟩
def entry832 : Entry := ⟨Dict.k172,(.mul .one (.mul .one (.mul .one (.atom Dict.k172)))),fun _ _ => by code_refl⟩
def entry833 : Entry := ⟨Dict.k20,(.mul .one red2245),fun _ _ => by code_refl⟩
def entry834 : Entry := ⟨(.moment .h (.raw [3,1,1,1,1])),(.mul .one red11234),fun _ _ => by code_refl⟩
def entry835 : Entry := ⟨(.moment .h (.raw [3,1,1,1])),(.mul .one red11255),fun _ _ => by code_refl⟩
def entry836 : Entry := ⟨(.moment .h (.raw [3,1,1,2])),(.mul .one red11276),fun _ _ => by code_refl⟩
def entry837 : Entry := ⟨(.moment .h (.raw [3,1,1])),(.mul .one red2672),fun _ _ => by code_refl⟩
def entry838 : Entry := ⟨(.moment .h (.raw [3,1,2])),(.mul .one red11315),fun _ _ => by code_refl⟩
def entry839 : Entry := ⟨(.moment .h (.raw [3,1,3])),(.mul .one red11328),fun _ _ => by code_refl⟩
def entry840 : Entry := ⟨(.moment .h (.raw [3,1])),(.mul .one red2627),fun _ _ => by code_refl⟩
def entry841 : Entry := ⟨(.moment .h (.raw [3,2,2])),(.mul .one red11360),fun _ _ => by code_refl⟩
def entry842 : Entry := ⟨(.moment .h (.raw [3,2])),(.mul .one red2282),fun _ _ => by code_refl⟩
def red11385 : Term Key := (.mul .one (.mul .one (.atom Dict.k39)))
def entry843 : Entry := ⟨Dict.k39,(.mul .one red11385),fun _ _ => by code_refl⟩
def red11389 : Term Key := (.mul .one (.mul .one (.atom Dict.k159)))
def entry844 : Entry := ⟨Dict.k159,(.mul .one red11389),fun _ _ => by code_refl⟩
def entry845 : Entry := ⟨Dict.k182,(.mul .one (.mul .one (.mul .one (.atom Dict.k182)))),fun _ _ => by code_refl⟩
def entry846 : Entry := ⟨Dict.k21,(.mul .one red2589),fun _ _ => by code_refl⟩
def entry847 : Entry := ⟨(.moment .h (.raw [4,1,1,1,1])),(.mul .one red11238),fun _ _ => by code_refl⟩
def entry848 : Entry := ⟨(.moment .h (.raw [4,1,1,1])),(.mul .one red11259),fun _ _ => by code_refl⟩
def entry849 : Entry := ⟨(.moment .h (.raw [4,1,1,2])),(.mul .one red11280),fun _ _ => by code_refl⟩
def entry850 : Entry := ⟨(.moment .h (.raw [4,1,1])),(.mul .one red11290),fun _ _ => by code_refl⟩
def entry851 : Entry := ⟨(.moment .h (.raw [4,1,2])),(.mul .one red11319),fun _ _ => by code_refl⟩
def entry852 : Entry := ⟨(.moment .h (.raw [4,1,3])),(.mul .one red11332),fun _ _ => by code_refl⟩
def entry853 : Entry := ⟨(.moment .h (.raw [4,1])),(.mul .one red11335),fun _ _ => by code_refl⟩
def entry854 : Entry := ⟨(.moment .h (.raw [4,2,2])),(.mul .one red11364),fun _ _ => by code_refl⟩
def entry855 : Entry := ⟨(.moment .h (.raw [4,2])),(.mul .one red11374),fun _ _ => by code_refl⟩
def entry856 : Entry := ⟨(.moment .h (.raw [4,3])),(.mul .one red11389),fun _ _ => by code_refl⟩
def red11398 : Term Key := (.mul .one (.mul .one (.atom Dict.k187)))
def entry857 : Entry := ⟨Dict.k187,(.mul .one red11398),fun _ _ => by code_refl⟩
def red11400 : Term Key := (.mul .one (.mul .one (.atom Dict.k32)))
def entry858 : Entry := ⟨Dict.k32,(.mul .one red11400),fun _ _ => by code_refl⟩
def entry859 : Entry := ⟨Dict.k37,(.mul .one (.mul .one (.mul .one (.atom Dict.k37)))),fun _ _ => by code_refl⟩
def entry860 : Entry := ⟨Dict.k40,(.mul .one (.mul .one (.mul .one (.atom Dict.k40)))),fun _ _ => by code_refl⟩
def entry861 : Entry := ⟨Dict.k149,(.mul .one (.mul .one (.mul .one (.atom Dict.k149)))),fun _ _ => by code_refl⟩
def entry862 : Entry := ⟨Dict.k165,(.mul .one (.mul .one (.mul .one (.atom Dict.k165)))),fun _ _ => by code_refl⟩
def entry863 : Entry := ⟨(.moment .h (.raw [])),(.mul .one (.mul .one (.mul .one red2310))),fun _ _ => by code_refl⟩
def red11417 : Term Key := (.mul .one (.mul .one (.atom Dict.k7)))
def entry864 : Entry := ⟨(.moment .h (.square .J .J)),(.mul .one red11417),fun _ _ => by code_refl⟩
def red11421 : Term Key := (.mul .one (.mul .one (.atom Dict.k10)))
def entry865 : Entry := ⟨(.moment .h (.square .J .U)),(.mul .one red11421),fun _ _ => by code_refl⟩
def entry866 : Entry := ⟨(.moment .h (.square .U .J)),(.mul .one red11421),fun _ _ => by code_refl⟩
def red11425 : Term Key := (.mul .one (.mul .one (.atom Dict.k13)))
def entry867 : Entry := ⟨(.moment .h (.square .U .U)),(.mul .one red11425),fun _ _ => by code_refl⟩
def entry868 : Entry := ⟨(.moment .p (.field .J [1])),(.mul .one (.mul .one red3338)),fun _ _ => by code_refl⟩
def entry869 : Entry := ⟨(.moment .p (.field .J [2])),(.mul .one (.mul .one red3360)),fun _ _ => by code_refl⟩
def entry870 : Entry := ⟨(.moment .p (.field .J [3])),(.mul .one (.mul .one red3370)),fun _ _ => by code_refl⟩
def entry871 : Entry := ⟨(.moment .p (.raw [1])),(.mul .one (.mul .one red2212)),fun _ _ => by code_refl⟩
def entry872 : Entry := ⟨(.moment .p (.raw [2])),(.mul .one (.mul .one red2208)),fun _ _ => by code_refl⟩
def red11434 : Term Key := (.mul .one (.mul .one (.atom Dict.k8)))
def entry873 : Entry := ⟨(.moment .p (.square .J .J)),(.mul .one (.add (.add red11417 red11434) red11008)),fun _ _ => by code_refl⟩
def red11440 : Term Key := (.mul .one (.mul .one (.atom Dict.k11)))
def entry874 : Entry := ⟨(.moment .p (.square .U .J)),(.mul .one (.add (.add red11421 red11440) red11012)),fun _ _ => by code_refl⟩
def red11446 : Term Key := (.mul .one (.mul .one (.atom Dict.k14)))
def entry875 : Entry := ⟨(.moment .p (.square .U .U)),(.mul .one (.add (.add red11425 red11446) red11016)),fun _ _ => by code_refl⟩
def red11453 : Term Key := (.div (.pow (.neg .one) 0) (.arg (.name .r)))
def red11456 : Term Key := (.div (.pow (.neg .one) 1) (.arg (.name .r)))
def red11457 : Term Key := (.mul red11456 (.mul .one red3248))
def red11459 : Term Key := (.div (.pow (.neg .one) 2) (.arg (.name .r)))
def red11460 : Term Key := (.mul red11459 (.mul .one red3286))
def red11462 : Term Key := (.div (.pow (.neg .one) 3) (.arg (.name .r)))
def red11463 : Term Key := (.mul red11462 (.mul .one red3324))
def red11465 : Term Key := (.div (.pow (.neg .one) 4) (.arg (.name .r)))
def entry876 : Entry := ⟨(.moment .q (.field .J [1,1,1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3248)) (.add red11457 (.add red11457 (.add red11460 (.add red11457 (.add red11460 (.add red11460 (.add red11463 (.add red11457 (.add red11460 (.add red11460 (.add red11463 (.add red11460 (.add red11463 (.add red11463 (.add (.mul red11465 (.mul .one red3380)) .zero)))))))))))))))) red11092)),fun _ _ => by code_refl⟩
def red11487 : Term Key := (.mul red11456 (.mul .one red3276))
def red11488 : Term Key := (.mul red11459 (.mul .one red3314))
def entry877 : Entry := ⟨(.moment .q (.field .J [1,1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3276)) (.add red11487 (.add red11487 (.add red11488 (.add red11487 (.add red11488 (.add red11488 (.add (.mul red11462 (.mul .one red3370)) .zero)))))))) red11096)),fun _ _ => by code_refl⟩
def red11502 : Term Key := (.mul red11456 (.mul .one red3286))
def red11503 : Term Key := (.mul red11459 (.mul .one red3324))
def entry878 : Entry := ⟨(.moment .q (.field .J [1,1,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3286)) (.add red11502 (.add red11502 (.add red11503 (.add red11502 (.add red11503 (.add (.mul red11459 (.mul .one red3350)) (.add (.mul red11462 (.mul .one red3380)) .zero)))))))) red11100)),fun _ _ => by code_refl⟩
def red11518 : Term Key := (.mul red11456 (.mul .one red3304))
def entry879 : Entry := ⟨(.moment .q (.field .J [1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3304)) (.add red11518 (.add red11518 (.add (.mul red11459 (.mul .one red3360)) .zero)))) red11104)),fun _ _ => by code_refl⟩
def red11528 : Term Key := (.mul red11456 (.mul .one red3314))
def entry880 : Entry := ⟨(.moment .q (.field .J [1,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3314)) (.add red11528 (.add red11528 (.add (.mul red11459 (.mul .one red3370)) .zero)))) red11108)),fun _ _ => by code_refl⟩
def red11538 : Term Key := (.mul red11456 (.mul .one red3324))
def red11540 : Term Key := (.add (.mul red11459 (.mul .one red3380)) .zero)
def entry881 : Entry := ⟨(.moment .q (.field .J [1,3])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3324)) (.add red11538 (.add red11538 red11540))) red11112)),fun _ _ => by code_refl⟩
def entry882 : Entry := ⟨(.moment .q (.field .J [1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3338)) (.add (.mul red11456 (.mul .one red3338)) .zero)) red11116)),fun _ _ => by code_refl⟩
def red11555 : Term Key := (.mul red11456 (.mul .one red3350))
def entry883 : Entry := ⟨(.moment .q (.field .J [2,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3350)) (.add red11555 (.add red11555 red11540))) red11120)),fun _ _ => by code_refl⟩
def entry884 : Entry := ⟨(.moment .q (.field .J [2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3360)) (.add (.mul red11456 (.mul .one red3360)) .zero)) red11124)),fun _ _ => by code_refl⟩
def entry885 : Entry := ⟨(.moment .q (.field .J [3])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3370)) (.add (.mul red11456 (.mul .one red3370)) .zero)) red11128)),fun _ _ => by code_refl⟩
def entry886 : Entry := ⟨(.moment .q (.field .J [4])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3380)) (.add (.mul red11456 (.mul .one red3380)) .zero)) red11132)),fun _ _ => by code_refl⟩
def entry887 : Entry := ⟨(.moment .q (.field .J [])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3395)) .zero) red11134)),fun _ _ => by code_refl⟩
def red11589 : Term Key := (.mul red11456 (.mul .one red3605))
def red11590 : Term Key := (.mul red11459 (.mul .one red3638))
def red11591 : Term Key := (.mul red11462 (.mul .one red3678))
def entry888 : Entry := ⟨(.moment .q (.field .U [1,1,1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3605)) (.add red11589 (.add red11589 (.add red11590 (.add red11589 (.add red11590 (.add red11590 (.add red11591 (.add red11589 (.add red11590 (.add red11590 (.add red11591 (.add red11590 (.add red11591 (.add red11591 (.add (.mul red11465 (.mul .one red3741)) .zero)))))))))))))))) red11138)),fun _ _ => by code_refl⟩
def red11613 : Term Key := (.mul red11456 (.mul .one red3626))
def red11614 : Term Key := (.mul red11459 (.mul .one red3666))
def entry889 : Entry := ⟨(.moment .q (.field .U [1,1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3626)) (.add red11613 (.add red11613 (.add red11614 (.add red11613 (.add red11614 (.add red11614 (.add (.mul red11462 (.mul .one red3729)) .zero)))))))) red11142)),fun _ _ => by code_refl⟩
def red11628 : Term Key := (.mul red11456 (.mul .one red3638))
def red11629 : Term Key := (.mul red11459 (.mul .one red3678))
def entry890 : Entry := ⟨(.moment .q (.field .U [1,1,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3638)) (.add red11628 (.add red11628 (.add red11629 (.add red11628 (.add red11629 (.add (.mul red11459 (.mul .one red3705)) (.add (.mul red11462 (.mul .one red3741)) .zero)))))))) red11146)),fun _ _ => by code_refl⟩
def red11644 : Term Key := (.mul red11456 (.mul .one red3654))
def entry891 : Entry := ⟨(.moment .q (.field .U [1,1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3654)) (.add red11644 (.add red11644 (.add (.mul red11459 (.mul .one red3717)) .zero)))) red11150)),fun _ _ => by code_refl⟩
def red11654 : Term Key := (.mul red11456 (.mul .one red3666))
def entry892 : Entry := ⟨(.moment .q (.field .U [1,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3666)) (.add red11654 (.add red11654 (.add (.mul red11459 (.mul .one red3729)) .zero)))) red11154)),fun _ _ => by code_refl⟩
def red11664 : Term Key := (.mul red11456 (.mul .one red3678))
def red11666 : Term Key := (.add (.mul red11459 (.mul .one red3741)) .zero)
def entry893 : Entry := ⟨(.moment .q (.field .U [1,3])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3678)) (.add red11664 (.add red11664 red11666))) red11158)),fun _ _ => by code_refl⟩
def entry894 : Entry := ⟨(.moment .q (.field .U [1])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3692)) (.add (.mul red11456 (.mul .one red3692)) .zero)) red11162)),fun _ _ => by code_refl⟩
def red11681 : Term Key := (.mul red11456 (.mul .one red3705))
def entry895 : Entry := ⟨(.moment .q (.field .U [2,2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3705)) (.add red11681 (.add red11681 red11666))) red11166)),fun _ _ => by code_refl⟩
def entry896 : Entry := ⟨(.moment .q (.field .U [2])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3717)) (.add (.mul red11456 (.mul .one red3717)) .zero)) red11170)),fun _ _ => by code_refl⟩
def entry897 : Entry := ⟨(.moment .q (.field .U [3])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3729)) (.add (.mul red11456 (.mul .one red3729)) .zero)) red11174)),fun _ _ => by code_refl⟩
def entry898 : Entry := ⟨(.moment .q (.field .U [4])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3741)) (.add (.mul red11456 (.mul .one red3741)) .zero)) red11178)),fun _ _ => by code_refl⟩
def entry899 : Entry := ⟨(.moment .q (.field .U [])),(.mul .one (.sub (.add (.mul red11453 (.mul (.mul (.arg (.name .r)) .one) red3755)) .zero) red11180)),fun _ _ => by code_refl⟩
def red11717 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4840)
def red11718 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4814)
def red11719 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4771)
def red11720 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4687)
def red11721 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4533)
def red11722 : Term Key := (.mul (.arg (.prob .all .prev 7)) red4255)
def red11725 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4799)
def red11726 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4756)
def red11727 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4672)
def red11728 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4518)
def red11729 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4240)
def red11730 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4788)
def red11731 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4744)
def red11732 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4660)
def red11733 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4506)
def red11734 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4228)
def red11735 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4723)
def red11736 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4638)
def red11737 : Term Key := (.mul (.arg (.prob .all .prev 6)) red4484)

#print axioms red11737
end Erdos1020.Slice.Traces.Moments.Code
