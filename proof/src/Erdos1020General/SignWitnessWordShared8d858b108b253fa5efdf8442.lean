import Erdos1020General.SignWitnessDyadShared8d858b108b253fa5efdf8442Table
import Erdos1020General.SignWitnessWordColumns

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option linter.all false

noncomputable section
namespace Erdos1020.Slice.SignWitness.Replay.S8d858b108
open Erdos1020.Dyad Erdos1020.Symbolic
open Word (slot)

def treeOf {b : ℕ} {t : Pack.Tree} (f : Stream) (_ : f = Pack.Tree.word b t) := t

def aEdgesTree : Pack.Tree := treeOf (b := 28) aEdges rfl
def aEdgesAll : ℕ := Word.glue 28 aEdgesTree
theorem aEdgesSame : aEdges = slot 28 aEdgesAll :=
  funext fun i => Word.word_glue (t := aEdgesTree) (by decide +kernel) i

def aOutTree : Pack.Tree := treeOf (b := 12) aOut rfl
def aOutAll : ℕ := Word.glue 12 aOutTree
theorem aOutSame : aOut = slot 12 aOutAll :=
  funext fun i => Word.word_glue (t := aOutTree) (by decide +kernel) i

def cEdgesTree : Pack.Tree := treeOf (b := 27) cEdges rfl
def cEdgesAll : ℕ := Word.glue 27 cEdgesTree
theorem cEdgesSame : cEdges = slot 27 cEdgesAll :=
  funext fun i => Word.word_glue (t := cEdgesTree) (by decide +kernel) i

def cOutTree : Pack.Tree := treeOf (b := 11) cOut rfl
def cOutAll : ℕ := Word.glue 11 cOutTree
theorem cOutSame : cOut = slot 11 cOutAll :=
  funext fun i => Word.word_glue (t := cOutTree) (by decide +kernel) i

def numerRowsRunsTree : Pack.Tree := treeOf (b := 33) numerRowsRuns rfl
def numerRowsRunsAll : ℕ := Word.glue 33 numerRowsRunsTree
theorem numerRowsRunsSame : numerRowsRuns = slot 33 numerRowsRunsAll :=
  funext fun i => Word.word_glue (t := numerRowsRunsTree) (by decide +kernel) i

def numerRowsItemsTree : Pack.Tree := treeOf (b := 42) numerRowsItems rfl
def numerRowsItemsAll : ℕ := Word.glue 42 numerRowsItemsTree
theorem numerRowsItemsSame : numerRowsItems = slot 42 numerRowsItemsAll :=
  funext fun i => Word.word_glue (t := numerRowsItemsTree) (by decide +kernel) i

def rowIdsTree : Pack.Tree := treeOf (b := 13) rowIds rfl
def rowIdsAll : ℕ := Word.glue 13 rowIdsTree
theorem rowIdsSame : rowIds = slot 13 rowIdsAll :=
  funext fun i => Word.word_glue (t := rowIdsTree) (by decide +kernel) i

def colsRunsTree : Pack.Tree := treeOf (b := 30) colsRuns rfl
def colsRunsAll : ℕ := Word.glue 30 colsRunsTree
theorem colsRunsSame : colsRuns = slot 30 colsRunsAll :=
  funext fun i => Word.word_glue (t := colsRunsTree) (by decide +kernel) i

def colsItemsTree : Pack.Tree := treeOf (b := 47) colsItems rfl
def colsItemsAll : ℕ := Word.glue 47 colsItemsTree
theorem colsItemsSame : colsItems = slot 47 colsItemsAll :=
  funext fun i => Word.word_glue (t := colsItemsTree) (by decide +kernel) i

def capsTree : Pack.Tree := treeOf (b := 13) caps rfl
def capsAll : ℕ := Word.glue 13 capsTree
theorem capsSame : caps = slot 13 capsAll :=
  funext fun i => Word.word_glue (t := capsTree) (by decide +kernel) i

theorem aFast : aSeq = stage 3764 (fun i => pair ((slot 28 aEdgesAll) i)) 2741 (slot 12 aOutAll) := by
  rw [← aEdgesSame,← aOutSame]
  rfl

theorem cFast : cSeq = stage 1430 (fun i => pair ((slot 27 cEdgesAll) i)) 2470 (slot 11 cOutAll) := by
  rw [← cEdgesSame,← cOutSame]
  rfl

theorem frame : numer = ⟨numer.powers,vec 2470 fun i => Replay.block
    (fun j => term (slot 42 numerRowsItemsAll j)) ((slot 33 numerRowsRunsAll) i)⟩ := by
  rw [← numerRowsItemsSame,← numerRowsRunsSame]
  rfl

theorem colsFast : layout.cols = vec 1891 fun i => Replay.block (fun j => Replay.bunch
    (slot 13 rowIdsAll) (slot 47 colsItemsAll j)) ((slot 30 colsRunsAll) i) := by
  rw [← rowIdsSame,← colsItemsSame,← colsRunsSame]
  rfl

theorem tableFast : table = ⟨layout,code,[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4, 11, 9, 9, 20, 14, 20, 14, 20, 14, 20, 14, 20, 14, 6, 6, 6, 6, 6, 6, 2, 2, 2, 2, 3, 4, 3, 4, 3, 2, 12, 3, 3, 3, 3, 3, 3, 4, 3, 3, 3, 3, 2, 2, 2, 4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 3, 4, 4, 14, 7, 18, 8, 14, 14, 7, 18, 8, 14, 14, 18, 14, 14, 7, 18, 8, 14, 14, 18, 14, 17, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 6, 6, 6, 6, 6, 6],1000,vec 1891 (slot 13 capsAll)⟩ := by
  rw [← capsSame]
  rfl

#print axioms frame
#print axioms colsFast
#print axioms tableFast
end Erdos1020.Slice.SignWitness.Replay.S8d858b108
end
