module

public import Whitefoot.ReadProgram.Report

@[expose] public section

namespace Kernel.ReadProgram

theorem done0 (g : Given) (p : SourceProgram) : readDone (readParallel g p) = complete g p := by
  unfold readDone complete
  rfl

theorem done1 (g : Given) (p : SourceProgram) : readDone (readParallel g p) = complete g p := by
  delta readDone complete
  rfl

theorem done2 (g : Given) (p : SourceProgram) : readDone (readParallel g p) = complete g p := by
  simp only [readDone, complete]

theorem try1 (g : Given) (p : SourceProgram) (done : readDone (readParallel g p) = complete g p) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  unfold readOnce
  rw [readingOf_read, done]
  dsimp only [readerChecks, Reader.symbolic, readerOf, reader]

theorem try2 (g : Given) (p : SourceProgram) (done : readDone (readParallel g p) = complete g p) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  unfold readOnce
  rw [readingOf_read, done]
  simp only [readerChecks, Reader.symbolic, readerOf, reader]

/-- The reader's fields at `p`, one by one. -/
theorem try3 (g : Given) (p : SourceProgram) (done : readDone (readParallel g p) = complete g p) :
    readOnce g p (readParallel g p) = readerChecks (reader g p.stdRoot) p := by
  unfold readOnce
  rw [readingOf_read, done]
  generalize project g p = r
  delta readerChecks readerOf reader
  rfl

end Kernel.ReadProgram
