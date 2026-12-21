import Erdos1020General.CodeLookup07

/-! Lookup substitutions checked against Book.reduced. -/

noncomputable section
namespace Erdos1020.Slice.Traces.Moments.Code
open Erdos1020.Domains
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def red9218 : Term Key := (.add red9206 (.add red9211 (.add red9212 (.add red9212 red9214))))
def red9228 : Term Key := (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9205 (.add red9210 (.add red9211 (.add red9206 (.add red9211 (.add red9212 red9218))))))))))
def red9253 : Term Key := (.add red9205 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9205 (.add red9210 (.add red9211 (.add red9206 (.add red9211 (.add red9212 red9228)))))))))))))))))))))))))
def red9265 : Term Key := (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 red9253))))))))))))
def red9290 : Term Key := (.add red9205 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9205 (.add red9210 (.add red9211 (.add red9206 (.add red9211 (.add red9212 red9265)))))))))))))))))))))))))
def red9315 : Term Key := (.add red9204 (.add red9209 (.add red9210 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 red9290)))))))))))))))))))))))))
def red9340 : Term Key := (.add red9206 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 red9315)))))))))))))))))))))))))
def red9365 : Term Key := (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9191 (.add red9201 (.add red9205 red9340)))))))))))))))))))))))))
def red9390 : Term Key := (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9184 (.add red9194 (.add red9196 (.add red9197 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 red9365)))))))))))))))))))))))))
def red9415 : Term Key := (.add red9161 (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9165 (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 red9390)))))))))))))))))))))))))
def red9440 : Term Key := (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9205 (.add red9210 (.add red9211 (.add red9206 (.add red9211 (.add red9212 (.add red9156 red9415)))))))))))))))))))))))))
def red9465 : Term Key := (.add red9209 (.add red9210 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 (.add red9205 red9440)))))))))))))))))))))))))
def red9490 : Term Key := (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 (.add red9204 red9465)))))))))))))))))))))))))
def red9515 : Term Key := (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9191 (.add red9201 (.add red9205 (.add red9206 red9490)))))))))))))))))))))))))
def red9540 : Term Key := (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9184 (.add red9194 (.add red9196 (.add red9197 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 red9515)))))))))))))))))))))))))
def red9565 : Term Key := (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9165 (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9168 red9540)))))))))))))))))))))))))
def red9590 : Term Key := (.add red9200 (.add red9204 (.add red9205 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 (.add red9204 (.add red9209 (.add red9210 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 (.add red9156 (.add red9161 red9565)))))))))))))))))))))))))
def red9615 : Term Key := (.add red9209 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 (.add red9204 (.add red9209 (.add red9210 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 red9590)))))))))))))))))))))))))
def red9638 : Term Key := (.add red9188 (.add red9189 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9188 (.add red9198 (.add red9202 (.add red9203 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9188 (.add red9198 (.add red9202 (.add red9203 (.add red9202 (.add (.mul (.arg (.prob .all .here 2)) red4259) (.add red9208 (.add red9203 (.add red9208 red9615)))))))))))))))))))))))
def red9663 : Term Key := (.add red9203 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9169 (.add red9179 (.add red9185 red9638)))))))))))))))))))))))))
def red9688 : Term Key := (.add red9186 (.add red9183 (.add red9193 (.add red9195 (.add red9196 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9188 (.add red9198 (.add red9202 red9663)))))))))))))))))))))))))
def red9713 : Term Key := (.add red9170 (.add red9164 (.add red9174 (.add red9177 (.add red9179 (.add red9180 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9167 (.add red9177 (.add red9183 (.add red9185 red9688)))))))))))))))))))))))))
def red9738 : Term Key := (.add red9200 (.add red9204 (.add red9205 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9191 (.add red9201 (.add red9205 (.add red9206 (.add red9155 (.add red9160 (.add red9164 (.add red9167 (.add red9169 red9713)))))))))))))))))))))))))
def red9763 : Term Key := (.add red9194 (.add red9196 (.add red9197 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 red9738)))))))))))))))))))))))))
def red9788 : Term Key := (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9184 red9763)))))))))))))))))))))))))
def red9813 : Term Key := (.add red9204 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9156 (.add red9161 (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9165 red9788)))))))))))))))))))))))))
def red9838 : Term Key := (.add red9196 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9188 (.add red9198 (.add red9202 (.add red9203 (.add red9189 (.add red9199 (.add red9203 red9813)))))))))))))))))))))))))
def red9863 : Term Key := (.add red9179 (.add red9180 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9183 (.add red9193 (.add red9195 red9838)))))))))))))))))))))))))
def red9888 : Term Key := (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9184 (.add red9194 (.add red9196 (.add red9197 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9187 (.add red9197 (.add red9200 (.add red9201 (.add red9155 (.add red9160 (.add red9164 (.add red9167 (.add red9169 (.add red9170 (.add red9164 (.add red9174 (.add red9177 red9863)))))))))))))))))))))))))
def red9913 : Term Key := (.add red9193 (.add red9195 (.add red9196 (.add red9184 (.add red9194 (.add red9196 (.add red9197 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9183 (.add red9193 (.add red9195 (.add red9196 (.add red9185 (.add red9195 (.add red9198 (.add red9199 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9168 red9888)))))))))))))))))))))))))
def red9936 : Term Key := (.add red9182 (.add red9183 (.add red9184 (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9166 (.add red9176 (.add red9182 (.add red9183 (.add red9184 (.add red9182 (.add (.mul (.arg (.prob .all .here 3)) red4539) (.add red9193 (.add red9194 (.add red9183 red9913)))))))))))))))))))))))
def red9961 : Term Key := (.add red9186 (.add red9187 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9171 (.add red9181 (.add red9187 (.add red9190 (.add red9191 (.add red9154 (.add red9159 (.add red9163 (.add red9166 (.add red9167 (.add red9168 (.add red9163 (.add red9173 (.add red9176 (.add red9177 (.add red9178 (.add red9166 (.add red9176 red9936)))))))))))))))))))))))))
def red9986 : Term Key := (.add red9186 (.add red9169 (.add red9179 (.add red9185 (.add red9188 (.add red9189 (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9156 (.add red9161 (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9165 (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9168 (.add red9178 (.add red9184 red9961)))))))))))))))))))))))))
def red10011 : Term Key := (.add red9167 (.add red9177 (.add red9183 (.add red9185 (.add red9186 (.add red9168 (.add red9178 (.add red9184 (.add red9186 (.add red9187 (.add red9155 (.add red9160 (.add red9164 (.add red9167 (.add red9169 (.add red9170 (.add red9164 (.add red9174 (.add red9177 (.add red9179 (.add red9180 (.add red9167 (.add red9177 (.add red9183 (.add red9185 red9986)))))))))))))))))))))))))
def red10036 : Term Key := (.add red9174 (.add red9177 (.add red9179 (.add red9180 (.add red9165 (.add red9175 (.add red9178 (.add red9180 (.add red9181 (.add red9154 (.add red9159 (.add red9163 (.add red9166 (.add red9167 (.add red9168 (.add red9163 (.add red9173 (.add red9176 (.add red9177 (.add red9178 (.add red9166 (.add red9176 (.add red9182 (.add red9183 (.add red9184 red10011)))))))))))))))))))))))))
def red10059 : Term Key := (.add red9156 (.add red9161 (.add red9165 (.add red9168 (.add red9170 (.add red9171 (.add red9153 (.add red9158 (.add red9162 (.add red9163 (.add red9164 (.add red9165 (.add red9162 (.add (.mul (.arg (.prob .all .here 4)) red4695) (.add red9173 (.add red9174 (.add red9175 (.add red9163 (.add red9173 (.add red9176 (.add red9177 (.add red9178 (.add red9164 red10036)))))))))))))))))))))))
def red10082 : Term Key := (.add (.mul (.arg (.prob .all .here 5)) red4781) (.add red9158 (.add red9159 (.add red9160 (.add red9161 (.add red9153 (.add red9158 (.add red9162 (.add red9163 (.add red9164 (.add red9165 (.add red9154 (.add red9159 (.add red9163 (.add red9166 (.add red9167 (.add red9168 (.add red9155 (.add red9160 (.add red9164 (.add red9167 (.add red9169 (.add red9170 red10059)))))))))))))))))))))))
def red10094 : Term Key := (.mul .one (.mul .one (.atom Dict.k208)))
def entry518 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,1,1])),(.mul .one (.sub (.mul .one (.add (.mul (.arg (.prob .all .here 7)) red4862) (.add (.mul (.arg (.prob .all .here 6)) red4832) (.add red9152 (.add red9153 (.add red9154 (.add red9155 (.add red9156 (.add red9152 red10082))))))))) red10094)),fun _ _ => by code_refl⟩
def red10100 : Term Key := (.mul .one (.mul .one (.atom Dict.k214)))
def red10102 : Term Key := (.mul .one (.sub (.mul .one red5880) red10100))
def entry519 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,1,2])),red10102,fun _ _ => by code_refl⟩
def red10105 : Term Key := (.mul (.arg (.prob .all .here 5)) red4750)
def red10106 : Term Key := (.mul (.arg (.prob .all .here 5)) red4666)
def red10107 : Term Key := (.mul (.arg (.prob .all .here 5)) red4512)
def red10108 : Term Key := (.mul (.arg (.prob .all .here 5)) red4234)
def red10110 : Term Key := (.mul (.arg (.prob .all .here 4)) red4620)
def red10111 : Term Key := (.mul (.arg (.prob .all .here 4)) red4466)
def red10112 : Term Key := (.mul (.arg (.prob .all .here 4)) red4188)
def red10113 : Term Key := (.mul (.arg (.prob .all .here 4)) red4584)
def red10114 : Term Key := (.mul (.arg (.prob .all .here 4)) red4430)
def red10115 : Term Key := (.mul (.arg (.prob .all .here 4)) red4152)
def red10116 : Term Key := (.mul (.arg (.prob .all .here 4)) red4361)
def red10117 : Term Key := (.mul (.arg (.prob .all .here 4)) red4083)
def red10118 : Term Key := (.mul (.arg (.prob .all .here 4)) red3959)
def red10120 : Term Key := (.mul (.arg (.prob .all .here 3)) red4393)
def red10121 : Term Key := (.mul (.arg (.prob .all .here 3)) red4115)
def red10122 : Term Key := (.mul (.arg (.prob .all .here 3)) red4323)
def red10123 : Term Key := (.mul (.arg (.prob .all .here 3)) red4045)
def red10124 : Term Key := (.mul (.arg (.prob .all .here 3)) red3921)
def red10125 : Term Key := (.mul (.arg (.prob .all .here 3)) red4294)
def red10126 : Term Key := (.mul (.arg (.prob .all .here 3)) red4016)
def red10127 : Term Key := (.mul (.arg (.prob .all .here 3)) red3892)
def red10128 : Term Key := (.mul (.arg (.prob .all .here 3)) red3842)
def red10130 : Term Key := (.mul (.arg (.prob .all .here 2)) red3987)
def red10131 : Term Key := (.mul (.arg (.prob .all .here 2)) red3813)
def red10132 : Term Key := (.mul (.arg (.prob .all .here 2)) red3791)
def red10136 : Term Key := (.add red10128 (.add red10131 (.add red10132 (.add red10132 red2512))))
def red10146 : Term Key := (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10127 (.add red2510 (.add red10131 (.add red10128 (.add red10131 (.add red10132 red10136))))))))))
def red10170 : Term Key := (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10126 (.add red10130 (.add red2510 (.add red10127 (.add red2510 (.add red10131 (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10127 (.add red2510 (.add red10131 (.add red10128 (.add red10131 (.add red10132 red10146))))))))))))))))))))))))
def red10183 : Term Key := (.add red10108 (.add red10112 (.add red10115 (.add red10117 (.add red10118 (.add red10115 (.add red10121 (.add red10123 (.add red10124 (.add red10117 (.add red10123 (.add red10126 (.add red10127 red10170)))))))))))))
def red10207 : Term Key := (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10126 (.add red10130 (.add red2510 (.add red10127 (.add red2510 (.add red10131 (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10127 (.add red2510 (.add red10131 (.add red10128 (.add red10131 (.add red10132 red10183))))))))))))))))))))))))
def red10231 : Term Key := (.add red2510 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10126 (.add red10130 (.add red2510 (.add red10127 (.add red2510 (.add red10131 (.add red10108 (.add red10112 (.add red10115 (.add red10117 (.add red10118 (.add red10115 (.add red10121 (.add red10123 (.add red10124 (.add red10117 (.add red10123 (.add red10126 (.add red10127 red10207))))))))))))))))))))))))
def red10252 : Term Key := (.add red10114 (.add red10120 (.add red10122 (.add red10123 (.add red10116 (.add red10122 (.add red10125 (.add red10126 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10116 (.add red10122 (.add red10125 (.add red10126 (.add red10125 (.add (.mul (.arg (.prob .all .here 2)) red4265) (.add red10130 (.add red10126 (.add red10130 red10231)))))))))))))))))))))
def red10275 : Term Key := (.add red10127 (.add red10108 (.add red10112 (.add red10115 (.add red10117 (.add red10118 (.add red10115 (.add red10121 (.add red10123 (.add red10124 (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10118 (.add red10124 (.add red10127 (.add red10128 (.add red10107 (.add red10111 (.add red10114 (.add red10116 (.add red10117 red10252)))))))))))))))))))))))
def red10298 : Term Key := (.add red10120 (.add red10122 (.add red10123 (.add red10115 (.add red10121 (.add red10123 (.add red10124 (.add red10107 (.add red10111 (.add red10114 (.add red10116 (.add red10117 (.add red10114 (.add red10120 (.add red10122 (.add red10123 (.add red10116 (.add red10122 (.add red10125 (.add red10126 (.add red10117 (.add red10123 (.add red10126 red10275)))))))))))))))))))))))
def red10319 : Term Key := (.add red10115 (.add red10107 (.add red10111 (.add red10114 (.add red10116 (.add red10117 (.add red10108 (.add red10112 (.add red10115 (.add red10117 (.add red10118 (.add red10106 (.add red10110 (.add red10113 (.add red10114 (.add red10115 (.add red10113 (.add (.mul (.arg (.prob .all .here 3)) red4547) (.add red10120 (.add red10121 (.add red10114 red10298)))))))))))))))))))))
def red10338 : Term Key := (.mul .one (.mul .one (.atom Dict.k197)))
def red10339 : Term Key := (.sub (.mul .one (.add (.mul (.arg (.prob .all .here 6)) red4847) (.add (.mul (.arg (.prob .all .here 5)) red4793) (.add red10105 (.add red10106 (.add red10107 (.add red10108 (.add red10105 (.add (.mul (.arg (.prob .all .here 4)) red4705) (.add red10110 (.add red10111 (.add red10112 (.add red10106 (.add red10110 (.add red10113 (.add red10114 red10319)))))))))))))))) red10338)
def entry520 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,1])),(.mul .one red10339),fun _ _ => by code_refl⟩
def red10344 : Term Key := (.mul .one (.mul .one (.atom Dict.k209)))
def red10346 : Term Key := (.mul .one (.sub (.mul .one (.add red9156 red9415)) red10344))
def entry521 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,2])),red10346,fun _ _ => by code_refl⟩
def red10350 : Term Key := (.mul .one (.mul .one (.atom Dict.k217)))
def red10352 : Term Key := (.mul .one (.sub (.mul .one (.add red4903 red5205)) red10350))
def entry522 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1,3])),red10352,fun _ _ => by code_refl⟩
def red10355 : Term Key := (.mul (.arg (.prob .all .here 4)) red4643)
def red10356 : Term Key := (.mul (.arg (.prob .all .here 4)) red4489)
def red10357 : Term Key := (.mul (.arg (.prob .all .here 4)) red4211)
def red10359 : Term Key := (.mul (.arg (.prob .all .here 3)) red4411)
def red10360 : Term Key := (.mul (.arg (.prob .all .here 3)) red4133)
def red10361 : Term Key := (.mul (.arg (.prob .all .here 3)) red4342)
def red10362 : Term Key := (.mul (.arg (.prob .all .here 3)) red4064)
def red10363 : Term Key := (.mul (.arg (.prob .all .here 3)) red3940)
def red10365 : Term Key := (.mul (.arg (.prob .all .here 2)) red4001)
def red10366 : Term Key := (.mul (.arg (.prob .all .here 2)) red3827)
def red10370 : Term Key := (.add red10363 (.add red2496 (.add red10366 (.add red10366 red2498))))
def red10380 : Term Key := (.add red10357 (.add red10360 (.add red10362 (.add red10363 (.add red10362 (.add red10365 (.add red2496 (.add red10363 (.add red2496 (.add red10366 red10370))))))))))
def red10402 : Term Key := (.add red10362 (.add red10363 (.add red10356 (.add red10359 (.add red10361 (.add red10362 (.add red10361 (.add (.mul (.arg (.prob .all .here 2)) red4279) (.add red10365 (.add red10362 (.add red10365 (.add red2496 (.add red10357 (.add red10360 (.add red10362 (.add red10363 (.add red10362 (.add red10365 (.add red2496 (.add red10363 (.add red2496 (.add red10366 red10380))))))))))))))))))))))
def red10421 : Term Key := (.mul .one (.mul .one (.atom Dict.k196)))
def red10422 : Term Key := (.sub (.mul .one (.add (.mul (.arg (.prob .all .here 5)) red4820) (.add (.mul (.arg (.prob .all .here 4)) red4727) (.add red10355 (.add red10356 (.add red10357 (.add red10355 (.add (.mul (.arg (.prob .all .here 3)) red4565) (.add red10359 (.add red10360 (.add red10356 (.add red10359 (.add red10361 (.add red10362 (.add red10357 (.add red10360 red10402)))))))))))))))) red10421)
def entry523 : Entry := ⟨(.moment .d (.raw [1,1,1,1,1])),(.mul .one red10422),fun _ _ => by code_refl⟩
def red10448 : Term Key := (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 red5055)))))))))))))))))))))))))
def red10473 : Term Key := (.add red4992 (.add red4998 (.add red4999 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 red10448)))))))))))))))))))))))))
def red10498 : Term Key := (.add red4994 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 (.add red4998 red10473)))))))))))))))))))))))))
def red10523 : Term Key := (.add red4987 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4973 (.add red4988 (.add red4993 red10498)))))))))))))))))))))))))
def red10548 : Term Key := (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4967 (.add red4982 (.add red4986 red10523)))))))))))))))))))))))))
def red10573 : Term Key := (.add red4918 (.add red4928 (.add red4934 (.add red4937 (.add red4938 (.add red4928 (.add red4948 (.add red4954 (.add red4957 (.add red4958 (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4937 (.add red4957 (.add red4967 (.add red4971 (.add red4972 (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 red10548)))))))))))))))))))))))))
def red10578 : Term Key := (.mul .one (.mul .one (.atom Dict.k215)))
def red10580 : Term Key := (.mul .one (.sub (.mul .one (.add red4902 red10573)) red10578))
def entry524 : Entry := ⟨(.moment .d (.raw [1,1,1,1,2,2])),red10580,fun _ _ => by code_refl⟩
def red10584 : Term Key := (.mul .one (.mul .one (.atom Dict.k199)))
def red10586 : Term Key := (.mul .one (.sub (.mul .one red10183) red10584))
def entry525 : Entry := ⟨(.moment .d (.raw [1,1,1,1,2])),red10586,fun _ _ => by code_refl⟩
def red10590 : Term Key := (.mul .one (.mul .one (.atom Dict.k210)))
def red10592 : Term Key := (.mul .one (.sub (.mul .one red9265) red10590))
def entry526 : Entry := ⟨(.moment .d (.raw [1,1,1,1,3])),red10592,fun _ _ => by code_refl⟩
def red10596 : Term Key := (.mul .one (.mul .one (.atom Dict.k231)))
def red10598 : Term Key := (.mul .one (.sub (.mul .one red5055) red10596))
def entry527 : Entry := ⟨(.moment .d (.raw [1,1,1,1,4])),red10598,fun _ _ => by code_refl⟩
def red10600 : Term Key := (.mul .one (.mul .one (.atom Dict.k45)))
def entry528 : Entry := ⟨(.moment .d (.raw [1,1,1,1])),(.mul .one (.sub (.mul .one red3202) red10600)),fun _ _ => by code_refl⟩
def red10627 : Term Key := (.add red9204 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9189 (.add red9199 (.add red9203 (.add red9204 (.add red9203 (.add red9208 (.add red9209 (.add red9204 (.add red9209 (.add red9210 (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 red9228)))))))))))))))))))))))))
def red10643 : Term Key := (.mul .one (.mul .one (.atom Dict.k216)))
def red10645 : Term Key := (.mul .one (.sub (.mul .one (.add red9170 (.add red9180 (.add red9186 (.add red9189 (.add red9190 (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9189 (.add red9199 (.add red9203 red10627))))))))))))) red10643))
def entry529 : Entry := ⟨(.moment .d (.raw [1,1,1,2,2])),red10645,fun _ _ => by code_refl⟩
def red10649 : Term Key := (.mul .one (.mul .one (.atom Dict.k198)))
def red10651 : Term Key := (.mul .one (.sub (.mul .one red10380) red10649))
def entry530 : Entry := ⟨(.moment .d (.raw [1,1,1,2])),red10651,fun _ _ => by code_refl⟩
def red10655 : Term Key := (.mul .one (.mul .one (.atom Dict.k202)))
def red10657 : Term Key := (.mul .one (.sub (.mul .one red10146) red10655))
def entry531 : Entry := ⟨(.moment .d (.raw [1,1,1,3])),red10657,fun _ _ => by code_refl⟩
def red10661 : Term Key := (.mul .one (.mul .one (.atom Dict.k230)))
def red10663 : Term Key := (.mul .one (.sub (.mul .one red9228) red10661))
def entry532 : Entry := ⟨(.moment .d (.raw [1,1,1,4])),red10663,fun _ _ => by code_refl⟩
def entry533 : Entry := ⟨(.moment .d (.raw [1,1,1])),(.mul .one (.sub (.mul .one red3173) red2307)),fun _ _ => by code_refl⟩
def entry534 : Entry := ⟨(.moment .d (.raw [1,1,2,1,1,1,1])),red10102,fun _ _ => by code_refl⟩
def entry535 : Entry := ⟨(.moment .d (.raw [1,1,2,1,1,1])),red10346,fun _ _ => by code_refl⟩
def entry536 : Entry := ⟨(.moment .d (.raw [1,1,2,1,1,2])),red10580,fun _ _ => by code_refl⟩
def entry537 : Entry := ⟨(.moment .d (.raw [1,1,2,1,1])),red10586,fun _ _ => by code_refl⟩
def entry538 : Entry := ⟨(.moment .d (.raw [1,1,2,1,2])),red10645,fun _ _ => by code_refl⟩
def red10691 : Term Key := (.add red4993 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 red5018)))))))))))))))))))))))))
def red10707 : Term Key := (.mul .one (.mul .one (.atom Dict.k218)))
def red10709 : Term Key := (.mul .one (.sub (.mul .one (.add red4938 (.add red4958 (.add red4968 (.add red4972 (.add red4973 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4972 (.add red4987 (.add red4992 red10691))))))))))))) red10707))
def entry539 : Entry := ⟨(.moment .d (.raw [1,1,2,1,3])),red10709,fun _ _ => by code_refl⟩
def entry540 : Entry := ⟨(.moment .d (.raw [1,1,2,1])),red10651,fun _ _ => by code_refl⟩
def red10719 : Term Key := (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 red5008))))))))))
def red10744 : Term Key := (.add red4987 (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4971 (.add red4986 (.add red4991 (.add red4992 (.add red4991 (.add red4997 (.add red4998 (.add red4992 (.add red4998 (.add red4999 (.add red4973 (.add red4988 (.add red4993 (.add red4994 (.add red4993 (.add red4999 (.add red5000 (.add red4994 (.add red5000 (.add red5001 red10719)))))))))))))))))))))))))
def red10760 : Term Key := (.mul .one (.mul .one (.atom Dict.k221)))
def red10762 : Term Key := (.mul .one (.sub (.mul .one (.add red4934 (.add red4954 (.add red4964 (.add red4967 (.add red4968 (.add red4964 (.add red4979 (.add red4982 (.add red4983 (.add red4967 (.add red4982 (.add red4986 red10744))))))))))))) red10760))
def entry541 : Entry := ⟨(.moment .d (.raw [1,1,2,2,2])),red10762,fun _ _ => by code_refl⟩
def red10776 : Term Key := (.mul .one (.mul .one (.atom Dict.k200)))
def red10778 : Term Key := (.mul .one (.sub (.mul .one (.add red10117 (.add red10123 (.add red10126 (.add red10127 (.add red10126 (.add red10130 (.add red2510 (.add red10127 (.add red2510 (.add red10131 red10136))))))))))) red10776))
def entry542 : Entry := ⟨(.moment .d (.raw [1,1,2,2])),red10778,fun _ _ => by code_refl⟩
def red10792 : Term Key := (.mul .one (.mul .one (.atom Dict.k219)))
def red10794 : Term Key := (.mul .one (.sub (.mul .one (.add red9190 (.add red9200 (.add red9204 (.add red9205 (.add red9204 (.add red9209 (.add red9210 (.add red9205 (.add red9210 (.add red9211 red9218))))))))))) red10792))
def entry543 : Entry := ⟨(.moment .d (.raw [1,1,2,3])),red10794,fun _ _ => by code_refl⟩
def red10798 : Term Key := (.mul .one (.mul .one (.atom Dict.k232)))
def red10800 : Term Key := (.mul .one (.sub (.mul .one red10719) red10798))
def entry544 : Entry := ⟨(.moment .d (.raw [1,1,2,4])),red10800,fun _ _ => by code_refl⟩
def red10803 : Term Key := (.mul .one (.sub (.mul .one red3154) red2379))
def entry545 : Entry := ⟨(.moment .d (.raw [1,1,2])),red10803,fun _ _ => by code_refl⟩
def red10806 : Term Key := (.mul .one (.sub (.mul .one red10370) red2429))
def entry546 : Entry := ⟨(.moment .d (.raw [1,1,3])),red10806,fun _ _ => by code_refl⟩
def red10810 : Term Key := (.mul .one (.mul .one (.atom Dict.k229)))
def red10812 : Term Key := (.mul .one (.sub (.mul .one red10136) red10810))
def entry547 : Entry := ⟨(.moment .d (.raw [1,1,4])),red10812,fun _ _ => by code_refl⟩
def entry548 : Entry := ⟨(.moment .d (.raw [1,1])),(.mul .one (.sub (.mul .one red2209) red2353)),fun _ _ => by code_refl⟩
def entry549 : Entry := ⟨(.moment .d (.raw [1,2,1,1,1,1])),red10346,fun _ _ => by code_refl⟩
def entry550 : Entry := ⟨(.moment .d (.raw [1,2,1,1,1])),red10586,fun _ _ => by code_refl⟩
def entry551 : Entry := ⟨(.moment .d (.raw [1,2,1,1,2])),red10645,fun _ _ => by code_refl⟩
def entry552 : Entry := ⟨(.moment .d (.raw [1,2,1,1])),red10651,fun _ _ => by code_refl⟩
def entry553 : Entry := ⟨(.moment .d (.raw [1,2,1,2])),red10778,fun _ _ => by code_refl⟩
def entry554 : Entry := ⟨(.moment .d (.raw [1,2,1,3])),red10794,fun _ _ => by code_refl⟩
def entry555 : Entry := ⟨(.moment .d (.raw [1,2,1])),red10803,fun _ _ => by code_refl⟩
def red10817 : Term Key := (.add red9205 (.add red9210 (.add red9211 (.add red9212 red9214))))
def red10831 : Term Key := (.mul .one (.mul .one (.atom Dict.k222)))
def red10833 : Term Key := (.mul .one (.sub (.mul .one (.add red9186 (.add red9196 (.add red9199 (.add red9200 (.add red9203 (.add red9208 (.add red9209 (.add red9205 (.add red9210 (.add red9211 red10817))))))))))) red10831))
def entry556 : Entry := ⟨(.moment .d (.raw [1,2,2,2])),red10833,fun _ _ => by code_refl⟩
def red10840 : Term Key := (.mul .one (.mul .one (.atom Dict.k201)))
def red10842 : Term Key := (.mul .one (.sub (.mul .one (.add red10362 (.add red10365 (.add red2496 (.add red10366 red2498))))) red10840))
def entry557 : Entry := ⟨(.moment .d (.raw [1,2,2])),red10842,fun _ _ => by code_refl⟩
def red10849 : Term Key := (.mul .one (.mul .one (.atom Dict.k203)))
def red10851 : Term Key := (.mul .one (.sub (.mul .one (.add red10127 (.add red2510 (.add red10131 (.add red10132 red2512))))) red10849))
def entry558 : Entry := ⟨(.moment .d (.raw [1,2,3])),red10851,fun _ _ => by code_refl⟩
def red10855 : Term Key := (.mul .one (.mul .one (.atom Dict.k233)))
def red10857 : Term Key := (.mul .one (.sub (.mul .one red10817) red10855))
def entry559 : Entry := ⟨(.moment .d (.raw [1,2,4])),red10857,fun _ _ => by code_refl⟩
def red10859 : Term Key := (.mul .one (.sub red2226 red2694))
def entry560 : Entry := ⟨(.moment .d (.raw [1,2])),red10859,fun _ _ => by code_refl⟩
def entry561 : Entry := ⟨(.moment .d (.raw [1,3,1,1,1,1])),red10352,fun _ _ => by code_refl⟩
def entry562 : Entry := ⟨(.moment .d (.raw [1,3,1,1,1])),red10592,fun _ _ => by code_refl⟩
def entry563 : Entry := ⟨(.moment .d (.raw [1,3,1,1,2])),red10709,fun _ _ => by code_refl⟩
def entry564 : Entry := ⟨(.moment .d (.raw [1,3,1,1])),red10657,fun _ _ => by code_refl⟩
def entry565 : Entry := ⟨(.moment .d (.raw [1,3,1,2])),red10794,fun _ _ => by code_refl⟩
def red10873 : Term Key := (.mul .one (.mul .one (.atom Dict.k220)))
def entry566 : Entry := ⟨(.moment .d (.raw [1,3,1,3])),(.mul .one (.sub (.mul .one (.add red4972 (.add red4987 (.add red4992 (.add red4993 (.add red4992 (.add red4998 (.add red4999 (.add red4993 (.add red4999 (.add red5000 red5008))))))))))) red10873)),fun _ _ => by code_refl⟩
def entry567 : Entry := ⟨(.moment .d (.raw [1,3,1])),red10806,fun _ _ => by code_refl⟩
def red10892 : Term Key := (.mul .one (.mul .one (.atom Dict.k223)))
def red10894 : Term Key := (.mul .one (.sub (.mul .one (.add red4968 (.add red4983 (.add red4987 (.add red4988 (.add red4992 (.add red4998 (.add red4999 (.add red4994 (.add red5000 (.add red5001 (.add red4994 (.add red5000 (.add red5001 (.add red5002 red5004))))))))))))))) red10892))
def entry568 : Entry := ⟨(.moment .d (.raw [1,3,2,2])),red10894,fun _ _ => by code_refl⟩
def entry569 : Entry := ⟨(.moment .d (.raw [1,3,2])),red10851,fun _ _ => by code_refl⟩
def red10901 : Term Key := (.mul .one (.mul .one (.atom Dict.k226)))
def red10903 : Term Key := (.mul .one (.sub (.mul .one (.add red9204 (.add red9209 (.add red9210 (.add red9212 red9214))))) red10901))
def entry570 : Entry := ⟨(.moment .d (.raw [1,3,3])),red10903,fun _ _ => by code_refl⟩
def red10910 : Term Key := (.mul .one (.mul .one (.atom Dict.k234)))
def red10912 : Term Key := (.mul .one (.sub (.mul .one (.add red4993 (.add red4999 (.add red5000 (.add red5002 red5004))))) red10910))
def entry571 : Entry := ⟨(.moment .d (.raw [1,3,4])),red10912,fun _ _ => by code_refl⟩
def red10914 : Term Key := (.mul .one (.sub red2488 red2715))
def entry572 : Entry := ⟨(.moment .d (.raw [1,3])),red10914,fun _ _ => by code_refl⟩
def red10918 : Term Key := (.mul .one (.mul .one (.atom Dict.k228)))
def red10920 : Term Key := (.mul .one (.sub (.mul .one (.add red10366 red2498)) red10918))
def entry573 : Entry := ⟨(.moment .d (.raw [1,4])),red10920,fun _ _ => by code_refl⟩
def entry574 : Entry := ⟨(.moment .d (.raw [1])),(.mul .one (.sub (.mul .one red2212) (.mul .one red2538))),fun _ _ => by code_refl⟩
def entry575 : Entry := ⟨(.moment .d (.raw [2,1,1,1,1])),red10586,fun _ _ => by code_refl⟩
def entry576 : Entry := ⟨(.moment .d (.raw [2,1,1,1])),red10651,fun _ _ => by code_refl⟩
def entry577 : Entry := ⟨(.moment .d (.raw [2,1,1,2])),red10778,fun _ _ => by code_refl⟩
def entry578 : Entry := ⟨(.moment .d (.raw [2,1,1])),red10803,fun _ _ => by code_refl⟩
def entry579 : Entry := ⟨(.moment .d (.raw [2,1,2])),red10842,fun _ _ => by code_refl⟩
def entry580 : Entry := ⟨(.moment .d (.raw [2,1,3])),red10851,fun _ _ => by code_refl⟩
def entry581 : Entry := ⟨(.moment .d (.raw [2,1])),red10859,fun _ _ => by code_refl⟩
def entry582 : Entry := ⟨(.moment .d (.raw [2,2,1,1,1,1])),red10580,fun _ _ => by code_refl⟩
def entry583 : Entry := ⟨(.moment .d (.raw [2,2,1,1,1])),red10645,fun _ _ => by code_refl⟩
def entry584 : Entry := ⟨(.moment .d (.raw [2,2,1,1,2])),red10762,fun _ _ => by code_refl⟩
def entry585 : Entry := ⟨(.moment .d (.raw [2,2,1,1])),red10778,fun _ _ => by code_refl⟩

#print axioms entry585
end Erdos1020.Slice.Traces.Moments.Code
