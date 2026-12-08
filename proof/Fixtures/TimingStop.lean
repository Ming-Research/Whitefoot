import Fixtures

-- Timing only: stops the Lean process after every fixture is built, so that
-- the build stage fails without a Lean error and its time is printed.
#eval (IO.Process.exit 1 : IO Unit)
