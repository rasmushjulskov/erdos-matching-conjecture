import Erdos1020General.CodeLookup12

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red17345 : Term Key := (.add red11836 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 red17322)))))))))))))))))))))))
def red17368 : Term Key := (.add red11825 (.add red11829 (.add red11830 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11814 (.add red11830 (.add red11835 red17345)))))))))))))))))))))))
def red17391 : Term Key := (.add red11806 (.add red11809 (.add red11810 (.add red11778 (.add red11799 (.add red11809 (.add red11813 (.add red11814 (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 red17368)))))))))))))))))))))))
def red17407 : Term Key := (.mul .one (.sub (.mul .one (.add red11743 (.add red11759 (.add red11769 (.add red11775 (.add red11778 (.add red11779 (.add red11769 (.add red11790 (.add red11796 (.add red11799 (.add red11800 (.add red11775 (.add red11796 red17391)))))))))))))) red11226))
def entry907 : Entry := ⟨(.moment .q (.raw [1,1,1,1,2,2])),red17407,fun _ _ => by code_refl⟩
def red17410 : Term Key := (.mul .one (.sub (.mul .one red17022) red11230))
def entry908 : Entry := ⟨(.moment .q (.raw [1,1,1,1,2])),red17410,fun _ _ => by code_refl⟩
def red17413 : Term Key := (.mul .one (.sub (.mul .one red16107) red11234))
def entry909 : Entry := ⟨(.moment .q (.raw [1,1,1,1,3])),red17413,fun _ _ => by code_refl⟩
def red17416 : Term Key := (.mul .one (.sub (.mul .one red11900) red11238))
def entry910 : Entry := ⟨(.moment .q (.raw [1,1,1,1,4])),red17416,fun _ _ => by code_refl⟩
def red17419 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3128)
def red17420 : Term Key := (.mul (.arg (.prob .all .prev 3)) red3150)
def red17422 : Term Key := (.mul (.arg (.prob .all .prev 2)) red2235)
def red17423 : Term Key := (.mul (.arg (.prob .all .prev 2)) red2485)
def red17425 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red2232) .zero)
def red17429 : Term Key := (.add red17420 (.add red17422 (.add red17423 (.add red17423 red17425))))
def entry911 : Entry := ⟨(.moment .q (.raw [1,1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 4)) red3190) (.add (.mul (.arg (.prob .all .prev 3)) red3089) (.add red17419 (.add red17420 (.add red17419 (.add (.mul (.arg (.prob .all .prev 2)) red3056) (.add red17422 (.add red17420 (.add red17422 (.add red17423 red17429))))))))))) red11182)),fun _ _ => by code_refl⟩
def red17465 : Term Key := (.add red16042 (.add red16046 (.add red16047 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16045 (.add red16050 (.add red16051 (.add red16046 (.add red16051 (.add red16052 (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 red16070)))))))))))))))))))))))
def red17482 : Term Key := (.mul .one (.sub (.mul .one (.add red16012 (.add red16022 (.add red16028 (.add red16031 (.add red16032 (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16031 (.add red16041 (.add red16045 (.add red16046 (.add red16032 red17465))))))))))))))) red11243))
def entry912 : Entry := ⟨(.moment .q (.raw [1,1,1,2,2])),red17482,fun _ _ => by code_refl⟩
def red17485 : Term Key := (.mul .one (.sub (.mul .one red17213) red11251))
def entry913 : Entry := ⟨(.moment .q (.raw [1,1,1,2])),red17485,fun _ _ => by code_refl⟩
def red17488 : Term Key := (.mul .one (.sub (.mul .one red16985) red11255))
def entry914 : Entry := ⟨(.moment .q (.raw [1,1,1,3])),red17488,fun _ _ => by code_refl⟩
def red17491 : Term Key := (.mul .one (.sub (.mul .one red16070) red11259))
def entry915 : Entry := ⟨(.moment .q (.raw [1,1,1,4])),red17491,fun _ _ => by code_refl⟩
def red17494 : Term Key := (.mul (.arg (.prob .all .prev 2)) red2221)
def red17496 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red2218) .zero)
def entry916 : Entry := ⟨(.moment .q (.raw [1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 3)) red3169) (.add (.mul (.arg (.prob .all .prev 2)) red3076) (.add red17494 (.add red17494 red17496))))) red2644)),fun _ _ => by code_refl⟩
def entry917 : Entry := ⟨(.moment .q (.raw [1,1,2,1,1,1,1])),red16938,fun _ _ => by code_refl⟩
def entry918 : Entry := ⟨(.moment .q (.raw [1,1,2,1,1,1])),red17179,fun _ _ => by code_refl⟩
def entry919 : Entry := ⟨(.moment .q (.raw [1,1,2,1,1,2])),red17407,fun _ _ => by code_refl⟩
def entry920 : Entry := ⟨(.moment .q (.raw [1,1,2,1,1])),red17410,fun _ _ => by code_refl⟩
def entry921 : Entry := ⟨(.moment .q (.raw [1,1,2,1,2])),red17482,fun _ _ => by code_refl⟩
def red17526 : Term Key := (.add red11831 (.add red11836 (.add red11837 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 red11863)))))))))))))))))))))))
def red17543 : Term Key := (.mul .one (.sub (.mul .one (.add red11779 (.add red11800 (.add red11810 (.add red11814 (.add red11815 (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11815 red17526))))))))))))))) red11247))
def entry922 : Entry := ⟨(.moment .q (.raw [1,1,2,1,3])),red17543,fun _ _ => by code_refl⟩
def entry923 : Entry := ⟨(.moment .q (.raw [1,1,2,1])),red17485,fun _ _ => by code_refl⟩
def red17553 : Term Key := (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 red11853))))))))))
def red17576 : Term Key := (.add red11826 (.add red11830 (.add red11831 (.add red11813 (.add red11829 (.add red11834 (.add red11835 (.add red11834 (.add red11841 (.add red11842 (.add red11835 (.add red11842 (.add red11843 (.add red11815 (.add red11831 (.add red11836 (.add red11837 (.add red11836 (.add red11843 (.add red11844 (.add red11837 (.add red11844 (.add red11845 red17553)))))))))))))))))))))))
def red17593 : Term Key := (.mul .one (.sub (.mul .one (.add red11775 (.add red11796 (.add red11806 (.add red11809 (.add red11810 (.add red11806 (.add red11822 (.add red11825 (.add red11826 (.add red11809 (.add red11825 (.add red11829 (.add red11830 (.add red11810 red17576))))))))))))))) red11268))
def entry924 : Entry := ⟨(.moment .q (.raw [1,1,2,2,2])),red17593,fun _ _ => by code_refl⟩
def red17606 : Term Key := (.mul .one (.sub (.mul .one (.add red16953 (.add red16959 (.add red16962 (.add red16963 (.add red16962 (.add red16966 (.add red16967 (.add red16963 (.add red16967 (.add red16968 red16975))))))))))) red11272))
def entry925 : Entry := ⟨(.moment .q (.raw [1,1,2,2])),red17606,fun _ _ => by code_refl⟩
def red17619 : Term Key := (.mul .one (.sub (.mul .one (.add red16032 (.add red16042 (.add red16046 (.add red16047 (.add red16046 (.add red16051 (.add red16052 (.add red16047 (.add red16052 (.add red16053 red16060))))))))))) red11276))
def entry926 : Entry := ⟨(.moment .q (.raw [1,1,2,3])),red17619,fun _ _ => by code_refl⟩
def red17622 : Term Key := (.mul .one (.sub (.mul .one red17553) red11280))
def entry927 : Entry := ⟨(.moment .q (.raw [1,1,2,4])),red17622,fun _ _ => by code_refl⟩
def red17625 : Term Key := (.mul .one (.sub (.mul .one red17429) red2658))
def entry928 : Entry := ⟨(.moment .q (.raw [1,1,2])),red17625,fun _ _ => by code_refl⟩
def red17628 : Term Key := (.mul .one (.sub (.mul .one red17203) red2672))
def entry929 : Entry := ⟨(.moment .q (.raw [1,1,3])),red17628,fun _ _ => by code_refl⟩
def red17631 : Term Key := (.mul .one (.sub (.mul .one red16975) red11290))
def entry930 : Entry := ⟨(.moment .q (.raw [1,1,4])),red17631,fun _ _ => by code_refl⟩
def red17634 : Term Key := (.add (.mul (.arg (.prob .all .prev 1)) red2197) .zero)
def entry931 : Entry := ⟨(.moment .q (.raw [1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 2)) red2203) red17634)) red2605)),fun _ _ => by code_refl⟩
def entry932 : Entry := ⟨(.moment .q (.raw [1,2,1,1,1,1])),red17179,fun _ _ => by code_refl⟩
def entry933 : Entry := ⟨(.moment .q (.raw [1,2,1,1,1])),red17410,fun _ _ => by code_refl⟩
def entry934 : Entry := ⟨(.moment .q (.raw [1,2,1,1,2])),red17482,fun _ _ => by code_refl⟩
def entry935 : Entry := ⟨(.moment .q (.raw [1,2,1,1])),red17485,fun _ _ => by code_refl⟩
def entry936 : Entry := ⟨(.moment .q (.raw [1,2,1,2])),red17606,fun _ _ => by code_refl⟩
def entry937 : Entry := ⟨(.moment .q (.raw [1,2,1,3])),red17619,fun _ _ => by code_refl⟩
def entry938 : Entry := ⟨(.moment .q (.raw [1,2,1])),red17625,fun _ _ => by code_refl⟩
def red17641 : Term Key := (.add red16047 (.add red16052 (.add red16053 (.add red16054 red16056))))
def red17654 : Term Key := (.mul .one (.sub (.mul .one (.add red16028 (.add red16038 (.add red16041 (.add red16042 (.add red16045 (.add red16050 (.add red16051 (.add red16047 (.add red16052 (.add red16053 red17641))))))))))) red11303))
def entry939 : Entry := ⟨(.moment .q (.raw [1,2,2,2])),red17654,fun _ _ => by code_refl⟩
def red17660 : Term Key := (.mul .one (.sub (.mul .one (.add red17192 (.add red17195 (.add red17196 (.add red17197 red17199))))) red11311))
def entry940 : Entry := ⟨(.moment .q (.raw [1,2,2])),red17660,fun _ _ => by code_refl⟩
def red17666 : Term Key := (.mul .one (.sub (.mul .one (.add red16963 (.add red16967 (.add red16968 (.add red16969 red16971))))) red11315))
def entry941 : Entry := ⟨(.moment .q (.raw [1,2,3])),red17666,fun _ _ => by code_refl⟩
def red17669 : Term Key := (.mul .one (.sub (.mul .one red17641) red11319))
def entry942 : Entry := ⟨(.moment .q (.raw [1,2,4])),red17669,fun _ _ => by code_refl⟩
def red17672 : Term Key := (.mul .one (.sub (.mul .one (.add red17494 red17496)) red2248))
def entry943 : Entry := ⟨(.moment .q (.raw [1,2])),red17672,fun _ _ => by code_refl⟩
def entry944 : Entry := ⟨(.moment .q (.raw [1,3,1,1,1,1])),red17182,fun _ _ => by code_refl⟩
def entry945 : Entry := ⟨(.moment .q (.raw [1,3,1,1,1])),red17413,fun _ _ => by code_refl⟩
def entry946 : Entry := ⟨(.moment .q (.raw [1,3,1,1,2])),red17543,fun _ _ => by code_refl⟩
def entry947 : Entry := ⟨(.moment .q (.raw [1,3,1,1])),red17488,fun _ _ => by code_refl⟩
def entry948 : Entry := ⟨(.moment .q (.raw [1,3,1,2])),red17619,fun _ _ => by code_refl⟩
def entry949 : Entry := ⟨(.moment .q (.raw [1,3,1,3])),(.mul .one (.sub (.mul .one (.add red11814 (.add red11830 (.add red11835 (.add red11836 (.add red11835 (.add red11842 (.add red11843 (.add red11836 (.add red11843 (.add red11844 red11853))))))))))) red11285)),fun _ _ => by code_refl⟩
def entry950 : Entry := ⟨(.moment .q (.raw [1,3,1])),red17628,fun _ _ => by code_refl⟩
def red17701 : Term Key := (.mul .one (.sub (.mul .one (.add red11810 (.add red11826 (.add red11830 (.add red11831 (.add red11835 (.add red11842 (.add red11843 (.add red11837 (.add red11844 (.add red11845 (.add red11837 (.add red11844 (.add red11845 (.add red11846 red11849))))))))))))))) red11307))
def entry951 : Entry := ⟨(.moment .q (.raw [1,3,2,2])),red17701,fun _ _ => by code_refl⟩
def entry952 : Entry := ⟨(.moment .q (.raw [1,3,2])),red17666,fun _ _ => by code_refl⟩
def red17707 : Term Key := (.mul .one (.sub (.mul .one (.add red16046 (.add red16051 (.add red16052 (.add red16054 red16056))))) red11328))
def entry953 : Entry := ⟨(.moment .q (.raw [1,3,3])),red17707,fun _ _ => by code_refl⟩
def red17713 : Term Key := (.mul .one (.sub (.mul .one (.add red11836 (.add red11843 (.add red11844 (.add red11846 red11849))))) red11332))
def entry954 : Entry := ⟨(.moment .q (.raw [1,3,4])),red17713,fun _ _ => by code_refl⟩
def red17716 : Term Key := (.mul .one (.sub (.mul .one (.add red17423 red17425)) red2627))
def entry955 : Entry := ⟨(.moment .q (.raw [1,3])),red17716,fun _ _ => by code_refl⟩
def red17719 : Term Key := (.mul .one (.sub (.mul .one (.add red17197 red17199)) red11335))
def entry956 : Entry := ⟨(.moment .q (.raw [1,4])),red17719,fun _ _ => by code_refl⟩
def entry957 : Entry := ⟨(.moment .q (.raw [1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 1)) red2200) .zero)) red2562)),fun _ _ => by code_refl⟩
def entry958 : Entry := ⟨(.moment .q (.raw [2,1,1,1,1])),red17410,fun _ _ => by code_refl⟩
def entry959 : Entry := ⟨(.moment .q (.raw [2,1,1,1])),red17485,fun _ _ => by code_refl⟩
def entry960 : Entry := ⟨(.moment .q (.raw [2,1,1,2])),red17606,fun _ _ => by code_refl⟩
def entry961 : Entry := ⟨(.moment .q (.raw [2,1,1])),red17625,fun _ _ => by code_refl⟩
def entry962 : Entry := ⟨(.moment .q (.raw [2,1,2])),red17660,fun _ _ => by code_refl⟩
def entry963 : Entry := ⟨(.moment .q (.raw [2,1,3])),red17666,fun _ _ => by code_refl⟩
def entry964 : Entry := ⟨(.moment .q (.raw [2,1])),red17672,fun _ _ => by code_refl⟩
def entry965 : Entry := ⟨(.moment .q (.raw [2,2,1,1,1,1])),red17407,fun _ _ => by code_refl⟩
def entry966 : Entry := ⟨(.moment .q (.raw [2,2,1,1,1])),red17482,fun _ _ => by code_refl⟩
def entry967 : Entry := ⟨(.moment .q (.raw [2,2,1,1,2])),red17593,fun _ _ => by code_refl⟩
def entry968 : Entry := ⟨(.moment .q (.raw [2,2,1,1])),red17606,fun _ _ => by code_refl⟩
def entry969 : Entry := ⟨(.moment .q (.raw [2,2,1,2])),red17654,fun _ _ => by code_refl⟩
def entry970 : Entry := ⟨(.moment .q (.raw [2,2,1,3])),red17701,fun _ _ => by code_refl⟩
def entry971 : Entry := ⟨(.moment .q (.raw [2,2,1])),red17660,fun _ _ => by code_refl⟩
def red17728 : Term Key := (.add red11831 (.add red11843 (.add red11845 (.add red11845 red11849))))
def entry972 : Entry := ⟨(.moment .q (.raw [2,2,2,2])),(.mul .one (.sub (.mul .one (.add red11796 (.add red11822 (.add red11829 (.add red11831 (.add red11829 (.add red11841 (.add red11843 (.add red11831 (.add red11843 (.add red11845 red17728))))))))))) red11352)),fun _ _ => by code_refl⟩
def entry973 : Entry := ⟨(.moment .q (.raw [2,2,2])),(.mul .one (.sub (.mul .one (.add red16959 (.add red16966 (.add red16968 (.add red16968 red16971))))) red11356)),fun _ _ => by code_refl⟩
def red17755 : Term Key := (.mul .one (.sub (.mul .one (.add red16042 (.add red16051 (.add red16053 (.add red16053 red16056))))) red11360))
def entry974 : Entry := ⟨(.moment .q (.raw [2,2,3])),red17755,fun _ _ => by code_refl⟩
def red17758 : Term Key := (.mul .one (.sub (.mul .one red17728) red11364))
def entry975 : Entry := ⟨(.moment .q (.raw [2,2,4])),red17758,fun _ _ => by code_refl⟩
def entry976 : Entry := ⟨(.moment .q (.raw [2,2])),(.mul .one (.sub (.mul .one (.add red17422 red17425)) red2265)),fun _ _ => by code_refl⟩
def red17766 : Term Key := (.mul .one (.sub (.mul .one (.add red17196 red17199)) red2282))
def entry977 : Entry := ⟨(.moment .q (.raw [2,3])),red17766,fun _ _ => by code_refl⟩
def red17769 : Term Key := (.mul .one (.sub (.mul .one (.add red16968 red16971)) red11374))
def entry978 : Entry := ⟨(.moment .q (.raw [2,4])),red17769,fun _ _ => by code_refl⟩
def entry979 : Entry := ⟨(.moment .q (.raw [2])),(.mul .one (.sub (.mul .one red17634) red2245)),fun _ _ => by code_refl⟩
def entry980 : Entry := ⟨(.moment .q (.raw [3,1,1,1,1])),red17413,fun _ _ => by code_refl⟩
def entry981 : Entry := ⟨(.moment .q (.raw [3,1,1,1])),red17488,fun _ _ => by code_refl⟩
def entry982 : Entry := ⟨(.moment .q (.raw [3,1,1,2])),red17619,fun _ _ => by code_refl⟩
def entry983 : Entry := ⟨(.moment .q (.raw [3,1,1])),red17628,fun _ _ => by code_refl⟩
def entry984 : Entry := ⟨(.moment .q (.raw [3,1,2])),red17666,fun _ _ => by code_refl⟩
def entry985 : Entry := ⟨(.moment .q (.raw [3,1,3])),red17707,fun _ _ => by code_refl⟩
def entry986 : Entry := ⟨(.moment .q (.raw [3,1])),red17716,fun _ _ => by code_refl⟩
def entry987 : Entry := ⟨(.moment .q (.raw [3,2,2])),red17755,fun _ _ => by code_refl⟩
def entry988 : Entry := ⟨(.moment .q (.raw [3,2])),red17766,fun _ _ => by code_refl⟩
def entry989 : Entry := ⟨(.moment .q (.raw [3,3])),(.mul .one (.sub (.mul .one (.add red16967 red16971)) red11385)),fun _ _ => by code_refl⟩
def red17780 : Term Key := (.mul .one (.sub (.mul .one (.add red16052 red16056)) red11389))
def entry990 : Entry := ⟨(.moment .q (.raw [3,4])),red17780,fun _ _ => by code_refl⟩
def entry991 : Entry := ⟨(.moment .q (.raw [3])),(.mul .one (.sub (.mul .one red17496) red2589)),fun _ _ => by code_refl⟩
def entry992 : Entry := ⟨(.moment .q (.raw [4,1,1,1,1])),red17416,fun _ _ => by code_refl⟩
def entry993 : Entry := ⟨(.moment .q (.raw [4,1,1,1])),red17491,fun _ _ => by code_refl⟩
def entry994 : Entry := ⟨(.moment .q (.raw [4,1,1,2])),red17622,fun _ _ => by code_refl⟩
def entry995 : Entry := ⟨(.moment .q (.raw [4,1,1])),red17631,fun _ _ => by code_refl⟩
def entry996 : Entry := ⟨(.moment .q (.raw [4,1,2])),red17669,fun _ _ => by code_refl⟩
def entry997 : Entry := ⟨(.moment .q (.raw [4,1,3])),red17713,fun _ _ => by code_refl⟩
def entry998 : Entry := ⟨(.moment .q (.raw [4,1])),red17719,fun _ _ => by code_refl⟩
def entry999 : Entry := ⟨(.moment .q (.raw [4,2,2])),red17758,fun _ _ => by code_refl⟩
def entry1000 : Entry := ⟨(.moment .q (.raw [4,2])),red17769,fun _ _ => by code_refl⟩
def entry1001 : Entry := ⟨(.moment .q (.raw [4,3])),red17780,fun _ _ => by code_refl⟩
def entry1002 : Entry := ⟨(.moment .q (.raw [4,4])),(.mul .one (.sub (.mul .one (.add red11843 red11849)) red11398)),fun _ _ => by code_refl⟩
def entry1003 : Entry := ⟨(.moment .q (.raw [4])),(.mul .one (.sub (.mul .one red17425) red11400)),fun _ _ => by code_refl⟩
def entry1004 : Entry := ⟨(.moment .q (.raw [])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .prev 0)) .one) .zero)) (.mul .one (.mul .one red2310)))),fun _ _ => by code_refl⟩
def entry1005 : Entry := ⟨(.moment .q (.square .J .J)),(.mul .one (.add red11434 red11008)),fun _ _ => by code_refl⟩
def red17800 : Term Key := (.mul .one (.add red11440 red11012))
def entry1006 : Entry := ⟨(.moment .q (.square .J .U)),red17800,fun _ _ => by code_refl⟩
def entry1007 : Entry := ⟨(.moment .q (.square .U .J)),red17800,fun _ _ => by code_refl⟩
def entry1008 : Entry := ⟨(.moment .q (.square .U .U)),(.mul .one (.add red11446 red11016)),fun _ _ => by code_refl⟩
def red17805 : Term Key := (.mul .one (.mul .one (.atom Dict.k91)))
def red17808 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red3342) (.mul (.arg (.name .B)) red17805))
def entry1009 : Entry := ⟨(.moment .t (.field .J [1])),(.mul .one red17808),fun _ _ => by code_refl⟩
def red17812 : Term Key := (.mul .one (.mul .one (.atom Dict.k98)))
def red17815 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red3364) (.mul (.arg (.name .B)) red17812))
def entry1010 : Entry := ⟨(.moment .t (.field .J [2])),(.mul .one red17815),fun _ _ => by code_refl⟩
def red17819 : Term Key := (.mul .one (.mul .one (.atom Dict.k106)))
def red17822 : Term Key := (.add (.mul (.sub .one (.arg (.name .B))) red3374) (.mul (.arg (.name .B)) red17819))
def entry1011 : Entry := ⟨(.moment .t (.field .J [3])),(.mul .one red17822),fun _ _ => by code_refl⟩
def entry1012 : Entry := ⟨(.moment .t (.raw [1,1])),(.mul .one red2374),fun _ _ => by code_refl⟩
def entry1013 : Entry := ⟨(.moment .t (.raw [1])),(.mul .one red2543),fun _ _ => by code_refl⟩
def entry1014 : Entry := ⟨(.moment .t (.raw [2])),(.mul .one red2755),fun _ _ => by code_refl⟩
def entry1015 : Entry := ⟨(.moment .t (.raw [3])),(.mul .one red2816),fun _ _ => by code_refl⟩
def entry1016 : Entry := ⟨(.moment .t (.raw [])),(.mul .one red2557),fun _ _ => by code_refl⟩
def red17831 : Term Key := (.mul .one (.mul .one (.atom Dict.k162)))
def entry1017 : Entry := ⟨(.moment .v (.field .J [1,1,1,1])),(.mul .one (.sub red3252 red17831)),fun _ _ => by code_refl⟩
def red17836 : Term Key := (.mul .one (.mul .one (.atom Dict.k145)))
def entry1018 : Entry := ⟨(.moment .v (.field .J [1,1,1])),(.mul .one (.sub red3280 red17836)),fun _ _ => by code_refl⟩
def red17841 : Term Key := (.mul .one (.mul .one (.atom Dict.k192)))
def red17843 : Term Key := (.mul .one (.sub red3290 red17841))
def entry1019 : Entry := ⟨(.moment .v (.field .J [1,1,2])),red17843,fun _ _ => by code_refl⟩
def red17846 : Term Key := (.mul .one (.mul .one (.atom Dict.k123)))
def entry1020 : Entry := ⟨(.moment .v (.field .J [1,1])),(.mul .one (.sub red3308 red17846)),fun _ _ => by code_refl⟩
def red17851 : Term Key := (.mul .one (.mul .one (.atom Dict.k146)))
def red17853 : Term Key := (.mul .one (.sub red3318 red17851))
def entry1021 : Entry := ⟨(.moment .v (.field .J [1,2])),red17853,fun _ _ => by code_refl⟩
def red17856 : Term Key := (.mul .one (.mul .one (.atom Dict.k193)))
def entry1022 : Entry := ⟨(.moment .v (.field .J [1,3])),(.mul .one (.sub red3328 red17856)),fun _ _ => by code_refl⟩
def entry1023 : Entry := ⟨(.moment .v (.field .J [1])),(.mul .one (.sub red3342 red17805)),fun _ _ => by code_refl⟩
def entry1024 : Entry := ⟨(.moment .v (.field .J [2,1,1])),red17843,fun _ _ => by code_refl⟩
def entry1025 : Entry := ⟨(.moment .v (.field .J [2,1])),red17853,fun _ _ => by code_refl⟩
def red17863 : Term Key := (.mul .one (.mul .one (.atom Dict.k194)))
def entry1026 : Entry := ⟨(.moment .v (.field .J [2,2])),(.mul .one (.sub red3354 red17863)),fun _ _ => by code_refl⟩
def entry1027 : Entry := ⟨(.moment .v (.field .J [2])),(.mul .one (.sub red3364 red17812)),fun _ _ => by code_refl⟩
def entry1028 : Entry := ⟨(.moment .v (.field .J [3])),(.mul .one (.sub red3374 red17819)),fun _ _ => by code_refl⟩
def red17872 : Term Key := (.mul .one (.mul .one (.atom Dict.k195)))
def entry1029 : Entry := ⟨(.moment .v (.field .J [4])),(.mul .one (.sub red3384 red17872)),fun _ _ => by code_refl⟩
def entry1030 : Entry := ⟨(.moment .v (.field .J [])),(.mul .one (.sub red3411 red11134)),fun _ _ => by code_refl⟩
def red17879 : Term Key := (.mul .one (.mul .one (.atom Dict.k161)))
def entry1031 : Entry := ⟨(.moment .v (.field .U [1,1,1,1])),(.mul .one (.sub red3609 red17879)),fun _ _ => by code_refl⟩
def red17884 : Term Key := (.mul .one (.mul .one (.atom Dict.k143)))
def entry1032 : Entry := ⟨(.moment .v (.field .U [1,1,1])),(.mul .one (.sub red3630 red17884)),fun _ _ => by code_refl⟩
def red17889 : Term Key := (.mul .one (.mul .one (.atom Dict.k188)))
def red17891 : Term Key := (.mul .one (.sub red3642 red17889))
def entry1033 : Entry := ⟨(.moment .v (.field .U [1,1,2])),red17891,fun _ _ => by code_refl⟩
def red17894 : Term Key := (.mul .one (.mul .one (.atom Dict.k121)))
def entry1034 : Entry := ⟨(.moment .v (.field .U [1,1])),(.mul .one (.sub red3658 red17894)),fun _ _ => by code_refl⟩
def red17899 : Term Key := (.mul .one (.mul .one (.atom Dict.k144)))
def red17901 : Term Key := (.mul .one (.sub red3670 red17899))
def entry1035 : Entry := ⟨(.moment .v (.field .U [1,2])),red17901,fun _ _ => by code_refl⟩
def red17904 : Term Key := (.mul .one (.mul .one (.atom Dict.k189)))
def entry1036 : Entry := ⟨(.moment .v (.field .U [1,3])),(.mul .one (.sub red3682 red17904)),fun _ _ => by code_refl⟩
def red17909 : Term Key := (.mul .one (.mul .one (.atom Dict.k89)))
def entry1037 : Entry := ⟨(.moment .v (.field .U [1])),(.mul .one (.sub red3696 red17909)),fun _ _ => by code_refl⟩
def entry1038 : Entry := ⟨(.moment .v (.field .U [2,1,1])),red17891,fun _ _ => by code_refl⟩
def entry1039 : Entry := ⟨(.moment .v (.field .U [2,1])),red17901,fun _ _ => by code_refl⟩
def red17914 : Term Key := (.mul .one (.mul .one (.atom Dict.k190)))
def entry1040 : Entry := ⟨(.moment .v (.field .U [2,2])),(.mul .one (.sub red3709 red17914)),fun _ _ => by code_refl⟩
def red17919 : Term Key := (.mul .one (.mul .one (.atom Dict.k96)))
def entry1041 : Entry := ⟨(.moment .v (.field .U [2])),(.mul .one (.sub red3721 red17919)),fun _ _ => by code_refl⟩
def red17924 : Term Key := (.mul .one (.mul .one (.atom Dict.k104)))
def entry1042 : Entry := ⟨(.moment .v (.field .U [3])),(.mul .one (.sub red3733 red17924)),fun _ _ => by code_refl⟩
def red17929 : Term Key := (.mul .one (.mul .one (.atom Dict.k191)))
def entry1043 : Entry := ⟨(.moment .v (.field .U [4])),(.mul .one (.sub red3745 red17929)),fun _ _ => by code_refl⟩
def entry1044 : Entry := ⟨(.moment .v (.field .U [])),(.mul .one (.sub red3759 red11180)),fun _ _ => by code_refl⟩
def red17942 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div .zero red272) (.mul .one (.atom Dict.k147))) (.mul .one (.atom Dict.k163))) (.arg (.name .m))))
def red17946 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k1) red272) (.mul .one (.atom Dict.k133))) (.mul .one (.atom Dict.k171))) (.arg (.name .m))))
def red17950 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k16) red272) (.mul .one (.atom Dict.k131))) (.mul .one (.atom Dict.k170))) (.arg (.name .m))))
def red17954 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k17) red272) (.mul .one (.atom Dict.k28))) (.mul .one (.atom Dict.k169))) (.arg (.name .m))))
def red17958 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k18) red272) (.mul .one (.atom Dict.k25))) (.mul .one (.atom Dict.k168))) (.arg (.name .m))))
def red17962 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k19) red272) (.mul .one (.atom Dict.k22))) (.mul .one (.atom Dict.k167))) (.arg (.name .m))))
def red17966 : Term Key := (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k148) red272) (.mul .one (.atom Dict.k3))) (.mul .one (.atom Dict.k166))) (.arg (.name .m))))
def red17971 : Term Key := (.add (.mul (.div .one (.arg (.name .r))) (.div (.sub (.mul (.div (.atom Dict.k164) red272) (.mul .one red2310)) (.mul .one (.atom Dict.k165))) (.arg (.name .m)))) .zero)

#print axioms red17971
end Erdos1020.Slice.Traces.Moments.Code
