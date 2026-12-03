import Tests

def main (args : List String) : IO Unit := do
  if args.contains "--differential" then
    Espresso.Tests.differentialFixtures
    return
  if args.contains "--pyeda-fixtures" then
    Espresso.Tests.pyedaFixtures
    return
  Espresso.Tests.checkConfig
  Espresso.Tests.checkPrimitives
  Espresso.Tests.checkRegressions
  Espresso.Tests.checkLastGasp
  Espresso.Tests.checkInputCovers
  Espresso.Tests.checkEssentialPrimes
  Espresso.Tests.checkPrimeEnumeration
  Espresso.Tests.checkCoverSelection
  Espresso.Tests.checkSuperFunctions
  Espresso.Tests.checkAllFunctions (if args.contains "--quick" then 3 else 4)
