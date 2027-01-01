module

public import Whitefoot.ReadProgram.Report

@[expose] public section

namespace Kernel.ReadProgram

theorem try1 (g : Given) (p : SourceProgram) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  have done : readDone (readParallel g p) = complete g p := rfl
  unfold readOnce
  rw [readingOf_read, done]
  dsimp only [readerChecks, Reader.symbolic, readerOf, reader]

theorem try2 (g : Given) (p : SourceProgram) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  have done : readDone (readParallel g p) = complete g p := rfl
  unfold readOnce
  rw [readingOf_read, done]
  dsimp only [readerChecks, Reader.symbolic, readerOf, reader]
  rfl

theorem try3 (g : Given) (p : SourceProgram) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  have done : readDone (readParallel g p) = complete g p := rfl
  unfold readOnce
  rw [readingOf_read, done]
  unfold readerChecks Reader.symbolic readerOf reader
  rfl

theorem try4 (g : Given) (p : SourceProgram) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  unfold readOnce
  rw [readingOf_read]
  with_unfolding_all rfl

set_option maxRecDepth 20000 in
theorem try5 (g : Given) (p : SourceProgram) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  unfold readOnce
  rw [readingOf_read]
  rfl

theorem try6 (g : Given) (p : SourceProgram) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  have done : readDone (readParallel g p) = complete g p := rfl
  unfold readOnce
  rw [readingOf_read, done]
  simp only [readerChecks, Reader.symbolic, readerOf, reader]

end Kernel.ReadProgram
