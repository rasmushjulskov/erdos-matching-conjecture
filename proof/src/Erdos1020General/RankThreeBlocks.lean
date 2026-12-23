import Erdos1020General.RankThreeFactor
import Erdos1020General.RankThreeVerdict

/-! All nonzero weight blocks of the low region are Gram blocks. -/

namespace Erdos1020.RankThree
open Symbolic Slice.Certificate
set_option Elab.async false
set_option maxRecDepth 100000

theorem Low.block149 : every (rowOk Low.weights 149 6 Low.rows149) 0 2 = true := by decide +kernel

theorem Low.block155 : every (rowOk Low.weights 155 6 Low.rows155) 0 2 = true := by decide +kernel

theorem Low.block168 : every (rowOk Low.weights 168 27 Low.rows168) 0 11 = true := by decide +kernel

theorem Low.block234 : every (rowOk Low.weights 234 27 Low.rows234) 0 9 = true := by decide +kernel

theorem Low.block279 : every (rowOk Low.weights 279 27 Low.rows279) 0 9 = true := by decide +kernel

theorem Low.block324 : every (rowOk Low.weights 324 57 Low.rows324) 0 20 = true := by decide +kernel

theorem Low.block639 : every (rowOk Low.weights 639 58 Low.rows639) 0 20 = true := by decide +kernel

theorem Low.block954 : every (rowOk Low.weights 954 58 Low.rows954) 0 20 = true := by decide +kernel

theorem Low.block1269 : every (rowOk Low.weights 1269 57 Low.rows1269) 0 20 = true := by decide +kernel

theorem Low.block1584 : every (rowOk Low.weights 1584 58 Low.rows1584) 0 20 = true := by decide +kernel

theorem Low.block1899 : every (rowOk Low.weights 1899 13 Low.rows1899) 0 6 = true := by decide +kernel

theorem Low.block1941 : every (rowOk Low.weights 1941 16 Low.rows1941) 0 6 = true := by decide +kernel

theorem Low.block1983 : every (rowOk Low.weights 1983 15 Low.rows1983) 0 6 = true := by decide +kernel

theorem Low.block2037 : every (rowOk Low.weights 2037 9 Low.rows2037) 0 3 = true := by decide +kernel

theorem Low.block2069 : every (rowOk Low.weights 2069 8 Low.rows2069) 0 3 = true := by decide +kernel

theorem Low.block2078 : every (rowOk Low.weights 2078 30 Low.rows2078) 0 12 = true := by decide +kernel

theorem Low.block2168 : every (rowOk Low.weights 2168 9 Low.rows2168) 0 3 = true := by decide +kernel

theorem Low.block2180 : every (rowOk Low.weights 2180 9 Low.rows2180) 0 3 = true := by decide +kernel

theorem Low.block2186 : every (rowOk Low.weights 2186 9 Low.rows2186) 0 3 = true := by decide +kernel

/-- Sizes of the nonzero blocks by their first index. -/
def Low.dim (o : ℕ) : ℕ :=
  if o = 149 then 2 else
  if o = 155 then 2 else
  if o = 168 then 11 else
  if o = 234 then 9 else
  if o = 279 then 9 else
  if o = 324 then 20 else
  if o = 639 then 20 else
  if o = 954 then 20 else
  if o = 1269 then 20 else
  if o = 1584 then 20 else
  if o = 1899 then 6 else
  if o = 1941 then 6 else
  if o = 1983 then 6 else
  if o = 2037 then 3 else
  if o = 2069 then 3 else
  if o = 2078 then 12 else
  if o = 2168 then 3 else
  if o = 2180 then 3 else
  if o = 2186 then 3 else 0

theorem Low.blocks (s : ℝ) (o : ℕ) (h : Low.dim o ≠ 0) :
    ∃ R, Represents (weight s Low.weights) o (Low.dim o) R := by
  by_cases e149 : o = 149
  · subst e149; exact block (d := 2) (by norm_num) fun _ h => every_at Low.block149 h
  by_cases e155 : o = 155
  · subst e155; exact block (d := 2) (by norm_num) fun _ h => every_at Low.block155 h
  by_cases e168 : o = 168
  · subst e168; exact block (d := 11) (by norm_num) fun _ h => every_at Low.block168 h
  by_cases e234 : o = 234
  · subst e234; exact block (d := 9) (by norm_num) fun _ h => every_at Low.block234 h
  by_cases e279 : o = 279
  · subst e279; exact block (d := 9) (by norm_num) fun _ h => every_at Low.block279 h
  by_cases e324 : o = 324
  · subst e324; exact block (d := 20) (by norm_num) fun _ h => every_at Low.block324 h
  by_cases e639 : o = 639
  · subst e639; exact block (d := 20) (by norm_num) fun _ h => every_at Low.block639 h
  by_cases e954 : o = 954
  · subst e954; exact block (d := 20) (by norm_num) fun _ h => every_at Low.block954 h
  by_cases e1269 : o = 1269
  · subst e1269; exact block (d := 20) (by norm_num) fun _ h => every_at Low.block1269 h
  by_cases e1584 : o = 1584
  · subst e1584; exact block (d := 20) (by norm_num) fun _ h => every_at Low.block1584 h
  by_cases e1899 : o = 1899
  · subst e1899; exact block (d := 6) (by norm_num) fun _ h => every_at Low.block1899 h
  by_cases e1941 : o = 1941
  · subst e1941; exact block (d := 6) (by norm_num) fun _ h => every_at Low.block1941 h
  by_cases e1983 : o = 1983
  · subst e1983; exact block (d := 6) (by norm_num) fun _ h => every_at Low.block1983 h
  by_cases e2037 : o = 2037
  · subst e2037; exact block (d := 3) (by norm_num) fun _ h => every_at Low.block2037 h
  by_cases e2069 : o = 2069
  · subst e2069; exact block (d := 3) (by norm_num) fun _ h => every_at Low.block2069 h
  by_cases e2078 : o = 2078
  · subst e2078; exact block (d := 12) (by norm_num) fun _ h => every_at Low.block2078 h
  by_cases e2168 : o = 2168
  · subst e2168; exact block (d := 3) (by norm_num) fun _ h => every_at Low.block2168 h
  by_cases e2180 : o = 2180
  · subst e2180; exact block (d := 3) (by norm_num) fun _ h => every_at Low.block2180 h
  by_cases e2186 : o = 2186
  · subst e2186; exact block (d := 3) (by norm_num) fun _ h => every_at Low.block2186 h
  exact absurd (by simp [*, Low.dim]) h

#print axioms Low.blocks

end Erdos1020.RankThree
