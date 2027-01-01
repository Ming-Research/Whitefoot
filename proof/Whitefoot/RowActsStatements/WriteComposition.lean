module

public import Whitefoot.RowActsStatements.Storage
public import Whitefoot.DescribeStatements.Others

@[expose] public section


namespace Kernel

def WritesTakeActs : Prop :=
  StepStaysCovered → AcceptedCodeFormed → EveryDescribed KeepsWays → ReferencesSelect → OthersAndAtomic →
    FramesAgree → ParametersReachStorage → WrittenPlacesLed → EveryDescribed WritesTake

end Kernel
