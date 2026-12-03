import Tests.Adapters

/-- Run adapter checks with Lean's interpreter; the large exhaustive core
suite is native. This avoids compiling mathlib's tactic code into the test
executable while still executing the real mathlib adapter. -/
def main : IO Unit := Espresso.Tests.Adapters.check
