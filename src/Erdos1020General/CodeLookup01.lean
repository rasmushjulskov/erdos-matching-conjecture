import Erdos1020General.CodeLookup00

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red476 : Term Key := (.mul .one (.mul .one (.atom Dict.k445)))
def entry117 : Entry := ⟨Dict.k445,(.mul .one red476),fun _ _ => by code_refl⟩
def red480 : Term Key := (.mul .one (.mul .one (.atom Dict.k443)))
def entry118 : Entry := ⟨Dict.k443,(.mul .one red480),fun _ _ => by code_refl⟩
def red484 : Term Key := (.mul .one (.sub .one (.atom Dict.k270)))
def entry119 : Entry := ⟨(.bin .h 1 0 (.raw [0])),(.mul (.mul (.arg (.rank .prev)) .one) (.mul .one red484)),fun _ _ => by code_refl⟩
def red489 : Term Key := (.mul .one (.mul .one (.atom Dict.k339)))
def entry120 : Entry := ⟨Dict.k339,(.mul .one red489),fun _ _ => by code_refl⟩
def red493 : Term Key := (.mul .one (.mul .one (.atom Dict.k332)))
def entry121 : Entry := ⟨Dict.k332,(.mul .one red493),fun _ _ => by code_refl⟩
def red497 : Term Key := (.mul .one (.mul .one (.atom Dict.k334)))
def entry122 : Entry := ⟨Dict.k334,(.mul .one red497),fun _ _ => by code_refl⟩
def red501 : Term Key := (.mul .one (.mul .one (.atom Dict.k325)))
def entry123 : Entry := ⟨Dict.k325,(.mul .one red501),fun _ _ => by code_refl⟩
def red505 : Term Key := (.mul .one (.mul .one (.atom Dict.k327)))
def entry124 : Entry := ⟨Dict.k327,(.mul .one red505),fun _ _ => by code_refl⟩
def entry125 : Entry := ⟨Dict.k335,(.mul .one (.mul .one (.mul .one (.atom Dict.k335)))),fun _ _ => by code_refl⟩
def red513 : Term Key := (.mul .one (.mul .one (.atom Dict.k282)))
def entry126 : Entry := ⟨Dict.k282,(.mul .one red513),fun _ _ => by code_refl⟩
def entry127 : Entry := ⟨(.bin .h 1 0 (.raw [2,1,1])),(.mul .one red497),fun _ _ => by code_refl⟩
def entry128 : Entry := ⟨(.bin .h 1 0 (.raw [2,1])),(.mul .one red505),fun _ _ => by code_refl⟩
def red517 : Term Key := (.mul .one (.mul .one (.atom Dict.k330)))
def entry129 : Entry := ⟨Dict.k330,(.mul .one red517),fun _ _ => by code_refl⟩
def red521 : Term Key := (.mul .one (.mul .one (.atom Dict.k288)))
def entry130 : Entry := ⟨Dict.k288,(.mul .one red521),fun _ _ => by code_refl⟩
def red525 : Term Key := (.mul .one (.mul .one (.atom Dict.k294)))
def entry131 : Entry := ⟨Dict.k294,(.mul .one red525),fun _ _ => by code_refl⟩
def red529 : Term Key := (.mul .one (.mul .one (.atom Dict.k300)))
def entry132 : Entry := ⟨Dict.k300,(.mul .one red529),fun _ _ => by code_refl⟩
def entry133 : Entry := ⟨(.bin .h 1 0 (.raw [])),(.mul .one (.mul .one red484)),fun _ _ => by code_refl⟩
def red534 : Term Key := (.mul .one (.mul .one (.atom Dict.k453)))
def entry134 : Entry := ⟨Dict.k453,(.mul .one red534),fun _ _ => by code_refl⟩
def red538 : Term Key := (.mul .one (.mul .one (.atom Dict.k452)))
def entry135 : Entry := ⟨Dict.k452,(.mul .one red538),fun _ _ => by code_refl⟩
def entry136 : Entry := ⟨(.bin .h 1 0 (.square .U .J)),(.mul .one red538),fun _ _ => by code_refl⟩
def red542 : Term Key := (.mul .one (.mul .one (.atom Dict.k447)))
def entry137 : Entry := ⟨Dict.k447,(.mul .one red542),fun _ _ => by code_refl⟩
def red546 : Term Key := (.mul .one (.mul .one (.atom Dict.k459)))
def entry138 : Entry := ⟨Dict.k459,(.mul .one red546),fun _ _ => by code_refl⟩
def red550 : Term Key := (.mul .one (.mul .one (.atom Dict.k455)))
def entry139 : Entry := ⟨Dict.k455,(.mul .one red550),fun _ _ => by code_refl⟩
def red554 : Term Key := (.mul .one (.mul .one (.atom Dict.k458)))
def entry140 : Entry := ⟨Dict.k458,(.mul .one red554),fun _ _ => by code_refl⟩
def red558 : Term Key := (.mul .one (.mul .one (.atom Dict.k454)))
def entry141 : Entry := ⟨Dict.k454,(.mul .one red558),fun _ _ => by code_refl⟩
def red562 : Term Key := (.mul .one (.mul .one (.atom Dict.k340)))
def entry142 : Entry := ⟨Dict.k340,(.mul .one red562),fun _ _ => by code_refl⟩
def red566 : Term Key := (.mul .one (.mul .one (.atom Dict.k333)))
def entry143 : Entry := ⟨Dict.k333,(.mul .one red566),fun _ _ => by code_refl⟩
def red570 : Term Key := (.mul .one (.mul .one (.atom Dict.k338)))
def entry144 : Entry := ⟨Dict.k338,(.mul .one red570),fun _ _ => by code_refl⟩
def red574 : Term Key := (.mul .one (.mul .one (.atom Dict.k326)))
def entry145 : Entry := ⟨Dict.k326,(.mul .one red574),fun _ _ => by code_refl⟩
def entry146 : Entry := ⟨(.bin .h 1 1 (.raw [2,1])),(.mul .one red570),fun _ _ => by code_refl⟩
def red578 : Term Key := (.mul .one (.mul .one (.atom Dict.k329)))
def entry147 : Entry := ⟨Dict.k329,(.mul .one red578),fun _ _ => by code_refl⟩
def entry148 : Entry := ⟨Dict.k356,(.mul .one (.mul .one (.mul .one (.atom Dict.k356)))),fun _ _ => by code_refl⟩
def red586 : Term Key := (.mul .one (.mul .one (.atom Dict.k283)))
def entry149 : Entry := ⟨Dict.k283,(.mul .one red586),fun _ _ => by code_refl⟩
def red590 : Term Key := (.mul .one (.mul .one (.atom Dict.k457)))
def entry150 : Entry := ⟨Dict.k457,(.mul .one red590),fun _ _ => by code_refl⟩
def red594 : Term Key := (.mul .one (.mul .one (.atom Dict.k456)))
def entry151 : Entry := ⟨Dict.k456,(.mul .one red594),fun _ _ => by code_refl⟩
def red598 : Term Key := (.mul .one (.mul .one (.atom Dict.k337)))
def entry152 : Entry := ⟨Dict.k337,(.mul .one red598),fun _ _ => by code_refl⟩
def red602 : Term Key := (.mul .one (.mul .one (.atom Dict.k328)))
def entry153 : Entry := ⟨Dict.k328,(.mul .one red602),fun _ _ => by code_refl⟩
def red606 : Term Key := (.mul .one (.mul .one (.atom Dict.k331)))
def entry154 : Entry := ⟨Dict.k331,(.mul .one red606),fun _ _ => by code_refl⟩
def red610 : Term Key := (.mul .one (.mul .one (.atom Dict.k289)))
def entry155 : Entry := ⟨Dict.k289,(.mul .one red610),fun _ _ => by code_refl⟩
def red614 : Term Key := (.mul .one (.mul .one (.atom Dict.k336)))
def entry156 : Entry := ⟨Dict.k336,(.mul .one red614),fun _ _ => by code_refl⟩
def red618 : Term Key := (.mul .one (.mul .one (.atom Dict.k295)))
def entry157 : Entry := ⟨Dict.k295,(.mul .one red618),fun _ _ => by code_refl⟩
def red622 : Term Key := (.mul .one (.mul .one (.atom Dict.k301)))
def entry158 : Entry := ⟨Dict.k301,(.mul .one red622),fun _ _ => by code_refl⟩
def red626 : Term Key := (.mul .one (.mul .one (.atom Dict.k468)))
def entry159 : Entry := ⟨Dict.k468,(.mul .one red626),fun _ _ => by code_refl⟩
def red630 : Term Key := (.mul .one (.mul .one (.atom Dict.k466)))
def entry160 : Entry := ⟨Dict.k466,(.mul .one red630),fun _ _ => by code_refl⟩
def red634 : Term Key := (.mul .one (.mul .one (.atom Dict.k467)))
def entry161 : Entry := ⟨Dict.k467,(.mul .one red634),fun _ _ => by code_refl⟩
def red638 : Term Key := (.mul .one (.mul .one (.atom Dict.k465)))
def entry162 : Entry := ⟨Dict.k465,(.mul .one red638),fun _ _ => by code_refl⟩
def red642 : Term Key := (.mul .one (.mul .one (.atom Dict.k463)))
def entry163 : Entry := ⟨Dict.k463,(.mul .one red642),fun _ _ => by code_refl⟩
def red646 : Term Key := (.mul .one (.mul .one (.atom Dict.k461)))
def entry164 : Entry := ⟨Dict.k461,(.mul .one red646),fun _ _ => by code_refl⟩
def red650 : Term Key := (.mul .one (.mul .one (.atom Dict.k462)))
def entry165 : Entry := ⟨Dict.k462,(.mul .one red650),fun _ _ => by code_refl⟩
def red654 : Term Key := (.mul .one (.mul .one (.atom Dict.k460)))
def entry166 : Entry := ⟨Dict.k460,(.mul .one red654),fun _ _ => by code_refl⟩
def red658 : Term Key := (.mul .one (.mul .one (.atom Dict.k470)))
def entry167 : Entry := ⟨Dict.k470,(.mul .one red658),fun _ _ => by code_refl⟩
def red662 : Term Key := (.mul .one (.mul .one (.atom Dict.k469)))
def entry168 : Entry := ⟨Dict.k469,(.mul .one red662),fun _ _ => by code_refl⟩
def red666 : Term Key := (.mul .one (.mul .one (.atom Dict.k464)))
def entry169 : Entry := ⟨Dict.k464,(.mul .one red666),fun _ _ => by code_refl⟩
def red670 : Term Key := (.mul .one (.mul .one (.atom Dict.k479)))
def entry170 : Entry := ⟨Dict.k479,(.mul .one red670),fun _ _ => by code_refl⟩
def red674 : Term Key := (.mul .one (.mul .one (.atom Dict.k477)))
def entry171 : Entry := ⟨Dict.k477,(.mul .one red674),fun _ _ => by code_refl⟩
def red678 : Term Key := (.mul .one (.mul .one (.atom Dict.k478)))
def entry172 : Entry := ⟨Dict.k478,(.mul .one red678),fun _ _ => by code_refl⟩
def red682 : Term Key := (.mul .one (.mul .one (.atom Dict.k476)))
def entry173 : Entry := ⟨Dict.k476,(.mul .one red682),fun _ _ => by code_refl⟩
def red686 : Term Key := (.mul .one (.mul .one (.atom Dict.k474)))
def entry174 : Entry := ⟨Dict.k474,(.mul .one red686),fun _ _ => by code_refl⟩
def red690 : Term Key := (.mul .one (.mul .one (.atom Dict.k472)))
def entry175 : Entry := ⟨Dict.k472,(.mul .one red690),fun _ _ => by code_refl⟩
def red694 : Term Key := (.mul .one (.mul .one (.atom Dict.k473)))
def entry176 : Entry := ⟨Dict.k473,(.mul .one red694),fun _ _ => by code_refl⟩
def red698 : Term Key := (.mul .one (.mul .one (.atom Dict.k471)))
def entry177 : Entry := ⟨Dict.k471,(.mul .one red698),fun _ _ => by code_refl⟩
def red702 : Term Key := (.mul .one (.mul .one (.atom Dict.k481)))
def entry178 : Entry := ⟨Dict.k481,(.mul .one red702),fun _ _ => by code_refl⟩
def red706 : Term Key := (.mul .one (.mul .one (.atom Dict.k480)))
def entry179 : Entry := ⟨Dict.k480,(.mul .one red706),fun _ _ => by code_refl⟩
def red710 : Term Key := (.mul .one (.mul .one (.atom Dict.k475)))
def entry180 : Entry := ⟨Dict.k475,(.mul .one red710),fun _ _ => by code_refl⟩
def red714 : Term Key := (.mul .one (.mul .one (.atom Dict.k487)))
def entry181 : Entry := ⟨Dict.k487,(.mul .one red714),fun _ _ => by code_refl⟩
def red718 : Term Key := (.mul .one (.mul .one (.atom Dict.k483)))
def entry182 : Entry := ⟨Dict.k483,(.mul .one red718),fun _ _ => by code_refl⟩
def red722 : Term Key := (.mul .one (.mul .one (.atom Dict.k486)))
def entry183 : Entry := ⟨Dict.k486,(.mul .one red722),fun _ _ => by code_refl⟩
def red726 : Term Key := (.mul .one (.mul .one (.atom Dict.k482)))
def entry184 : Entry := ⟨Dict.k482,(.mul .one red726),fun _ _ => by code_refl⟩
def red730 : Term Key := (.mul .one (.mul .one (.atom Dict.k485)))
def entry185 : Entry := ⟨Dict.k485,(.mul .one red730),fun _ _ => by code_refl⟩
def red734 : Term Key := (.mul .one (.mul .one (.atom Dict.k484)))
def entry186 : Entry := ⟨Dict.k484,(.mul .one red734),fun _ _ => by code_refl⟩
def red738 : Term Key := (.mul .one (.mul .one (.atom Dict.k379)))
def entry187 : Entry := ⟨Dict.k379,(.mul .one red738),fun _ _ => by code_refl⟩
def red742 : Term Key := (.mul .one (.mul .one (.atom Dict.k375)))
def entry188 : Entry := ⟨Dict.k375,(.mul .one red742),fun _ _ => by code_refl⟩
def red746 : Term Key := (.mul .one (.mul .one (.atom Dict.k377)))
def entry189 : Entry := ⟨Dict.k377,(.mul .one red746),fun _ _ => by code_refl⟩
def red750 : Term Key := (.mul .one (.mul .one (.atom Dict.k304)))
def entry190 : Entry := ⟨Dict.k304,(.mul .one red750),fun _ _ => by code_refl⟩
def red754 : Term Key := (.mul .one (.mul .one (.atom Dict.k370)))
def entry191 : Entry := ⟨Dict.k370,(.mul .one red754),fun _ _ => by code_refl⟩
def red758 : Term Key := (.mul .one (.mul .one (.atom Dict.k366)))
def entry192 : Entry := ⟨Dict.k366,(.mul .one red758),fun _ _ => by code_refl⟩
def red762 : Term Key := (.mul .one (.mul .one (.atom Dict.k368)))
def entry193 : Entry := ⟨Dict.k368,(.mul .one red762),fun _ _ => by code_refl⟩
def red766 : Term Key := (.mul .one (.mul .one (.atom Dict.k303)))
def entry194 : Entry := ⟨Dict.k303,(.mul .one red766),fun _ _ => by code_refl⟩
def red770 : Term Key := (.mul .one (.mul .one (.atom Dict.k383)))
def entry195 : Entry := ⟨Dict.k383,(.mul .one red770),fun _ _ => by code_refl⟩
def red774 : Term Key := (.mul .one (.mul .one (.atom Dict.k381)))
def entry196 : Entry := ⟨Dict.k381,(.mul .one red774),fun _ _ => by code_refl⟩
def red778 : Term Key := (.mul .one (.mul .one (.atom Dict.k372)))
def entry197 : Entry := ⟨Dict.k372,(.mul .one red778),fun _ _ => by code_refl⟩
def red782 : Term Key := (.mul .one (.mul .one (.atom Dict.k405)))
def entry198 : Entry := ⟨Dict.k405,(.mul .one red782),fun _ _ => by code_refl⟩
def red786 : Term Key := (.mul .one (.mul .one (.atom Dict.k401)))
def entry199 : Entry := ⟨Dict.k401,(.mul .one red786),fun _ _ => by code_refl⟩
def red790 : Term Key := (.mul .one (.mul .one (.atom Dict.k403)))
def entry200 : Entry := ⟨Dict.k403,(.mul .one red790),fun _ _ => by code_refl⟩
def red794 : Term Key := (.mul .one (.mul .one (.atom Dict.k306)))
def entry201 : Entry := ⟨Dict.k306,(.mul .one red794),fun _ _ => by code_refl⟩
def red798 : Term Key := (.mul .one (.mul .one (.atom Dict.k396)))
def entry202 : Entry := ⟨Dict.k396,(.mul .one red798),fun _ _ => by code_refl⟩
def red802 : Term Key := (.mul .one (.mul .one (.atom Dict.k392)))
def entry203 : Entry := ⟨Dict.k392,(.mul .one red802),fun _ _ => by code_refl⟩
def red806 : Term Key := (.mul .one (.mul .one (.atom Dict.k394)))
def entry204 : Entry := ⟨Dict.k394,(.mul .one red806),fun _ _ => by code_refl⟩
def red810 : Term Key := (.mul .one (.mul .one (.atom Dict.k305)))
def entry205 : Entry := ⟨Dict.k305,(.mul .one red810),fun _ _ => by code_refl⟩
def red814 : Term Key := (.mul .one (.mul .one (.atom Dict.k409)))
def entry206 : Entry := ⟨Dict.k409,(.mul .one red814),fun _ _ => by code_refl⟩
def red818 : Term Key := (.mul .one (.mul .one (.atom Dict.k407)))
def entry207 : Entry := ⟨Dict.k407,(.mul .one red818),fun _ _ => by code_refl⟩
def red822 : Term Key := (.mul .one (.mul .one (.atom Dict.k398)))
def entry208 : Entry := ⟨Dict.k398,(.mul .one red822),fun _ _ => by code_refl⟩
def red826 : Term Key := (.mul .one (.mul .one (.atom Dict.k429)))
def entry209 : Entry := ⟨Dict.k429,(.mul .one red826),fun _ _ => by code_refl⟩
def red830 : Term Key := (.mul .one (.mul .one (.atom Dict.k416)))
def entry210 : Entry := ⟨Dict.k416,(.mul .one red830),fun _ _ => by code_refl⟩
def red834 : Term Key := (.mul .one (.mul .one (.atom Dict.k427)))
def entry211 : Entry := ⟨Dict.k427,(.mul .one red834),fun _ _ => by code_refl⟩
def red838 : Term Key := (.mul .one (.mul .one (.atom Dict.k414)))
def entry212 : Entry := ⟨Dict.k414,(.mul .one red838),fun _ _ => by code_refl⟩
def red842 : Term Key := (.mul .one (.mul .one (.atom Dict.k423)))
def entry213 : Entry := ⟨Dict.k423,(.mul .one red842),fun _ _ => by code_refl⟩
def red846 : Term Key := (.mul .one (.mul .one (.atom Dict.k421)))
def entry214 : Entry := ⟨Dict.k421,(.mul .one red846),fun _ _ => by code_refl⟩
def entry215 : Entry := ⟨(.bin .q 0 0 (.field .J [1,1])),(.mul .one (.sub red626 red357)),fun _ _ => by code_refl⟩
def entry216 : Entry := ⟨(.bin .q 0 0 (.field .J [1])),(.mul .one (.sub red630 red361)),fun _ _ => by code_refl⟩
def entry217 : Entry := ⟨(.bin .q 0 0 (.field .J [2])),(.mul .one (.sub red634 red365)),fun _ _ => by code_refl⟩
def entry218 : Entry := ⟨(.bin .q 0 0 (.field .J [])),(.mul .one (.sub red638 red369)),fun _ _ => by code_refl⟩
def entry219 : Entry := ⟨(.bin .q 0 0 (.field .U [1,1])),(.mul .one (.sub red642 red373)),fun _ _ => by code_refl⟩
def entry220 : Entry := ⟨(.bin .q 0 0 (.field .U [1])),(.mul .one (.sub red646 red377)),fun _ _ => by code_refl⟩
def entry221 : Entry := ⟨(.bin .q 0 0 (.field .U [2])),(.mul .one (.sub red650 red381)),fun _ _ => by code_refl⟩
def entry222 : Entry := ⟨(.bin .q 0 0 (.field .U [])),(.mul .one (.sub red654 red385)),fun _ _ => by code_refl⟩
def red886 : Term Key := (.sub (.mul red273 (.sub (.mul red273 .one) .zero)) (.add (.sub (.mul red285 .one) .zero) .zero))
def red870 : Term Key := (.add (.sub (.mul red296 .one) .zero) .zero)
def red879 : Term Key := (.sub (.mul red285 (.sub (.mul red273 .one) .zero)) red870)
def red871 : Term Key := (.sub (.mul red273 (.sub (.mul red285 .one) .zero)) red870)
def red893 : Term Key := (.sub (.mul red273 red886) (.add red879 (.add red871 .zero)))
def red865 : Term Key := (.add (.sub (.mul red307 .one) .zero) .zero)
def red877 : Term Key := (.sub (.mul red296 (.sub (.mul red273 .one) .zero)) red865)
def red866 : Term Key := (.sub (.mul red273 (.sub (.mul red296 .one) .zero)) red865)
def red889 : Term Key := (.sub (.mul red285 red886) (.add red877 (.add red866 .zero)))
def red868 : Term Key := (.sub (.mul red285 (.sub (.mul red285 .one) .zero)) red865)
def red883 : Term Key := (.sub (.mul red273 red879) (.add red877 (.add red868 .zero)))
def red875 : Term Key := (.sub (.mul red273 red871) (.add red868 (.add red866 .zero)))
def red898 : Term Key := (.sub (.mul red273 red893) (.add red889 (.add red883 (.add red875 .zero))))
def red903 : Term Key := (.mul (.arg (.prob .tail .prev 3)) red883)
def red904 : Term Key := (.mul (.arg (.prob .tail .prev 3)) red875)
def red907 : Term Key := (.mul (.arg (.prob .tail .prev 2)) red868)
def red908 : Term Key := (.mul (.arg (.prob .tail .prev 2)) red866)
def red910 : Term Key := (.add (.mul (.arg (.prob .tail .prev 1)) (.sub (.mul red307 .one) .zero)) .zero)
def red914 : Term Key := (.add red904 (.add red907 (.add red908 (.add red908 red910))))
def red924 : Term Key := (.add (.mul (.arg (.prob .tail .prev 4)) red898) (.add (.mul (.arg (.prob .tail .prev 3)) red889) (.add red903 (.add red904 (.add red903 (.add (.mul (.arg (.prob .tail .prev 2)) red877) (.add red907 (.add red904 (.add red907 (.add red908 red914))))))))))
def entry223 : Entry := ⟨(.bin .q 0 0 (.raw [1,1,1,1])),(.mul .one (.sub (.mul .one red924) red395)),fun _ _ => by code_refl⟩
def red930 : Term Key := (.mul (.arg (.prob .tail .prev 2)) red871)
def red933 : Term Key := (.add red930 (.add (.mul (.arg (.prob .tail .prev 1)) (.sub (.mul red296 .one) .zero)) .zero))
def red936 : Term Key := (.add (.mul (.arg (.prob .tail .prev 3)) red893) (.add (.mul (.arg (.prob .tail .prev 2)) red879) (.add red930 red933)))
def entry224 : Entry := ⟨(.bin .q 0 0 (.raw [1,1,1])),(.mul .one (.sub (.mul .one red936) red399)),fun _ _ => by code_refl⟩
def red942 : Term Key := (.mul .one (.sub (.mul .one red914) red403))
def entry225 : Entry := ⟨(.bin .q 0 0 (.raw [1,1,2])),red942,fun _ _ => by code_refl⟩
def red944 : Term Key := (.add (.mul (.arg (.prob .tail .prev 2)) red886) red339)

#print axioms red944
end Erdos1020.Slice.Traces.Moments.Code
