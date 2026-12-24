import Erdos1020General.SignWitnessDyadSharedcdda8d093073ffea0ef1597eTable
import Erdos1020General.SignWitnessWordColumns

set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option linter.all false

noncomputable section
namespace Erdos1020.Slice.SignWitness.Replay.Scdda8d093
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

def cEdgesTree : Pack.Tree := treeOf (b := 25) cEdges rfl
def cEdgesAll : ℕ := Word.glue 25 cEdgesTree
theorem cEdgesSame : cEdges = slot 25 cEdgesAll :=
  funext fun i => Word.word_glue (t := cEdgesTree) (by decide +kernel) i

def cOutTree : Pack.Tree := treeOf (b := 9) cOut rfl
def cOutAll : ℕ := Word.glue 9 cOutTree
theorem cOutSame : cOut = slot 9 cOutAll :=
  funext fun i => Word.word_glue (t := cOutTree) (by decide +kernel) i

def numerRowsRunsTree : Pack.Tree := treeOf (b := 32) numerRowsRuns rfl
def numerRowsRunsAll : ℕ := Word.glue 32 numerRowsRunsTree
theorem numerRowsRunsSame : numerRowsRuns = slot 32 numerRowsRunsAll :=
  funext fun i => Word.word_glue (t := numerRowsRunsTree) (by decide +kernel) i

def numerRowsItemsTree : Pack.Tree := treeOf (b := 42) numerRowsItems rfl
def numerRowsItemsAll : ℕ := Word.glue 42 numerRowsItemsTree
theorem numerRowsItemsSame : numerRowsItems = slot 42 numerRowsItemsAll :=
  funext fun i => Word.word_glue (t := numerRowsItemsTree) (by decide +kernel) i

def rowIdsTree : Pack.Tree := treeOf (b := 12) rowIds rfl
def rowIdsAll : ℕ := Word.glue 12 rowIdsTree
theorem rowIdsSame : rowIds = slot 12 rowIdsAll :=
  funext fun i => Word.word_glue (t := rowIdsTree) (by decide +kernel) i

def colsRunsTree : Pack.Tree := treeOf (b := 29) colsRuns rfl
def colsRunsAll : ℕ := Word.glue 29 colsRunsTree
theorem colsRunsSame : colsRuns = slot 29 colsRunsAll :=
  funext fun i => Word.word_glue (t := colsRunsTree) (by decide +kernel) i

def colsItemsTree : Pack.Tree := treeOf (b := 46) colsItems rfl
def colsItemsAll : ℕ := Word.glue 46 colsItemsTree
theorem colsItemsSame : colsItems = slot 46 colsItemsAll :=
  funext fun i => Word.word_glue (t := colsItemsTree) (by decide +kernel) i

def capsTree : Pack.Tree := treeOf (b := 13) caps rfl
def capsAll : ℕ := Word.glue 13 capsTree
theorem capsSame : caps = slot 13 capsAll :=
  funext fun i => Word.word_glue (t := capsTree) (by decide +kernel) i

theorem aFast : aSeq = stage 2089 (fun i => pair ((slot 28 aEdgesAll) i)) 1399 (slot 12 aOutAll) := by
  rw [← aEdgesSame,← aOutSame]
  rfl

theorem cFast : cSeq = stage 361 (fun i => pair ((slot 25 cEdgesAll) i)) 1106 (slot 9 cOutAll) := by
  rw [← cEdgesSame,← cOutSame]
  rfl

theorem frame : numer = ⟨numer.powers,vec 1106 fun i => Replay.block
    (fun j => term (slot 42 numerRowsItemsAll j)) ((slot 32 numerRowsRunsAll) i)⟩ := by
  rw [← numerRowsItemsSame,← numerRowsRunsSame]
  rfl

theorem colsFast : layout.cols = vec 602 fun i => Replay.block (fun j => Replay.bunch
    (slot 12 rowIdsAll) (slot 46 colsItemsAll j)) ((slot 29 colsRunsAll) i) := by
  rw [← rowIdsSame,← colsItemsSame,← colsRunsSame]
  rfl

theorem tableFast : table = ⟨layout,code,[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4, 11, 9, 9, 20, 14, 20, 14, 20, 14, 20, 14, 20, 14, 6, 6, 6, 6, 6, 6, 2, 2, 2, 2, 3, 4, 3, 4, 3, 2, 12, 3, 3, 3, 3, 3, 3],1000,vec 602 (slot 13 capsAll)⟩ := by
  rw [← capsSame]
  rfl

#print axioms frame
#print axioms colsFast
#print axioms tableFast
end Erdos1020.Slice.SignWitness.Replay.Scdda8d093
end
