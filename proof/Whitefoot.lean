import Whitefoot.Value
import Whitefoot.Sparse
import Whitefoot.Prelude.Maps
import Whitefoot.Prelude.MapRows
import Whitefoot.Store
import Whitefoot.Step
import Whitefoot.Strand
import Whitefoot.Execution
import Whitefoot.Heap
import Whitefoot.Objects
import Whitefoot.Interpreter
import Whitefoot.Statements
import Whitefoot.HappensBefore
import Whitefoot.RaceByEvents
import Whitefoot.Grammar
import Whitefoot.Lexer
import Whitefoot.Literals
import Whitefoot.Terminals
import Whitefoot.Analysis
import Whitefoot.Derive
import Whitefoot.Segments
import Whitefoot.Front
import Whitefoot.Render
import Whitefoot.Delivery
import Whitefoot.Constructs
import Whitefoot.Forward
import Whitefoot.Rows
import Whitefoot.Forms
import Whitefoot.Example
import Whitefoot.Embed
import Whitefoot.Literal
import Whitefoot.Prelude.Text
import Whitefoot.Prelude.Read
import Whitefoot.Prelude.Records
import Whitefoot.Prelude.Boundary
import Whitefoot.Prelude.Storage
import Whitefoot.Prelude.Supplied
import Whitefoot.Prelude.Statements
import Whitefoot.Prelude.ReadData
import Whitefoot.Prelude.ReadBytes
import Whitefoot.Prelude.ReadTokens
import Whitefoot.Prelude.ReadItems
import Whitefoot.Prelude.ReadProof
import Whitefoot.Prelude.Linked
import Whitefoot.SyntaxProof.Lowered
import Whitefoot.SyntaxProof.Embedded
import Whitefoot.SyntaxProof.FloatInterval
import Whitefoot.SyntaxStatements
import Whitefoot.SyntaxProof.Shared
import Whitefoot.SyntaxProof.Lexer
import Whitefoot.SyntaxProof.Spelling
import Whitefoot.SyntaxProof.Rounding
import Whitefoot.SyntaxProof.FloatLeast
import Whitefoot.SyntaxProof.GrammarDataKernel
import Whitefoot.SyntaxProof.GrammarData
import Whitefoot.SyntaxProof.TablesCert
import Whitefoot.SyntaxProof.TablesFirstAuxCheck
import Whitefoot.SyntaxProof.TablesFollowAuxCheck
import Whitefoot.SyntaxProof.TablesFirstCheck
import Whitefoot.SyntaxProof.TablesFollowCheck
import Whitefoot.SyntaxProof.TablesArmsCheck
import Whitefoot.SyntaxProof.TablesBits
import Whitefoot.SyntaxProof.TablesPacked
import Whitefoot.SyntaxProof.TablesAux
import Whitefoot.SyntaxProof.TablesModel
import Whitefoot.SyntaxProof.Tables
import Whitefoot.SyntaxProof.ShapeCert
import Whitefoot.SyntaxProof.Shape
import Whitefoot.SyntaxProof.SelectData
import Whitefoot.SyntaxProof.Select
import Whitefoot.SyntaxProof.LoweringNames
import Whitefoot.SyntaxProof.Lowering
import Whitefoot.SyntaxProof.Recognize
import Whitefoot.SyntaxProof.DeliveryGrammar
import Whitefoot.SyntaxProof.DeliveryBasics
import Whitefoot.SyntaxProof.DeliveryShape
import Whitefoot.SyntaxProof.DeliveryWalk
import Whitefoot.SyntaxProof.DeliveryBlocks
import Whitefoot.SyntaxProof.DeliveryLeaves
import Whitefoot.SyntaxProof.DeliveryCore
import Whitefoot.SyntaxProof.DeliveryTrees
import Whitefoot.SyntaxProof.Delivery
import Whitefoot.SyntaxProof.RenderLexTables
import Whitefoot.SyntaxProof.RenderLex
import Whitefoot.SyntaxProof.RenderInverseLex
import Whitefoot.SyntaxProof.RenderInverseTree
import Whitefoot.SyntaxProof.RenderInverseLayout
import Whitefoot.SyntaxProof.RenderInverseChunks
import Whitefoot.SyntaxProof.RenderInverse
import Whitefoot.SyntaxProof.WorkedData
import Whitefoot.SyntaxProof.WorkedChars
import Whitefoot.SyntaxProof.WorkedFacts
import Whitefoot.SyntaxProof.WorkedTables
import Whitefoot.SyntaxProof.WorkedBytes
import Whitefoot.SyntaxProof.WorkedTokens
import Whitefoot.SyntaxProof.WorkedShapes
import Whitefoot.SyntaxProof.WorkedSegments
import Whitefoot.SyntaxProof.WorkedRender
import Whitefoot.SyntaxProof.WorkedGive
import Whitefoot.SyntaxProof.WorkedSound
import Whitefoot.SyntaxProof.WorkedToks
import Whitefoot.SyntaxProof.WorkedCanon
import Whitefoot.SyntaxProof.LiteralRecord
import Whitefoot.SyntaxProof.Worked
import Whitefoot.SyntaxProof.Compose
import Whitefoot.RelSetting
import Whitefoot.Relation
import Whitefoot.RelMeaning
import Whitefoot.Contract
import Whitefoot.RelStatements
import Whitefoot.RelReads
import Whitefoot.RelProofs
import Whitefoot.RelFrames
import Whitefoot.RelRead
import Whitefoot.RelSubstitution
import Whitefoot.StateSetting
import Whitefoot.State
import Whitefoot.StateSources
import Whitefoot.StateJoin
import Whitefoot.StateCall
import Whitefoot.StateCode
import Whitefoot.StateSource
import Whitefoot.StateSourceEdges
import Whitefoot.StateSummaries
import Whitefoot.StateSourceCode
import Whitefoot.StateStatements
import Whitefoot.StateProof.Basics
import Whitefoot.StateProof.Growing
import Whitefoot.StateProof.Selections
import Whitefoot.StateProof.Values
import Whitefoot.StateProof.Edges
import Whitefoot.StateProof.Writes.Observations
import Whitefoot.StateProof.Writes.Contents
import Whitefoot.StateProof.Writes
import Whitefoot.StateProof.Extend
import Whitefoot.StateProof.Extend.Base
import Whitefoot.StateProof.Extend.Reads
import Whitefoot.StateProof.Extend.Writes
import Whitefoot.StateProof.Extend.ValuesFor
import Whitefoot.StateProof.Extend.Acts
import Whitefoot.StateProof.Extend.Call
import Whitefoot.StateProof.Extend.Entry
import Whitefoot.StateProof.Extend.Header
import Whitefoot.StateProof.Extend.JoinForms
import Whitefoot.StateProof.Extend.Join
import Whitefoot.StateProof.ReadMap.Steps
import Whitefoot.StateProof.ReadMap.Source
import Whitefoot.StateProof.ReadMap.Norm
import Whitefoot.StateProof.ReadMap.Read
import Whitefoot.StateProof.ReadMap.Clause
import Whitefoot.StateProof.ReadMap
import Whitefoot.StateProof.Frozen
import Whitefoot.StateProof.FrozenValue
import Whitefoot.StateProof.ReadKey
import Whitefoot.StateProof.PointReads
import Whitefoot.StateProof.ValuesFor
import Whitefoot.StateProof.Entry
import Whitefoot.StateProof.JoinStages
import Whitefoot.StateProof.Join
import Whitefoot.StateProof.Bounds.Lin
import Whitefoot.StateProof.Bounds.Forms
import Whitefoot.StateProof.Bounds.Places
import Whitefoot.StateProof.Bounds.Contents
import Whitefoot.StateProof.Bounds.Fold
import Whitefoot.StateProof.Bounds.Join
import Whitefoot.StateProof.Bounds
import Whitefoot.StateProof.JoinParts
import Whitefoot.StateProof.Header
import Whitefoot.StateProof.Header.Binder
import Whitefoot.StateProof.Header.Invariants
import Whitefoot.StateProof.Header.Iterations
import Whitefoot.StateProof.Header.Observed
import Whitefoot.StateProof.Header.Summaries
import Whitefoot.StateProof.Header.Windows
import Whitefoot.StateProof.Call
import Whitefoot.StateProof.CallReads
import Whitefoot.StateProof.CallWrites.Observed
import Whitefoot.StateProof.CallWrites.Mixed
import Whitefoot.StateProof.Header.Places
import Whitefoot.StateProof.CallWrites.Places
import Whitefoot.StateProof.CallWrites.Fold
import Whitefoot.StateProof.CallWrites.Roots
import Whitefoot.StateProof.CallWrites.Stored
import Whitefoot.StateProof.CallWrites
import Whitefoot.StateProof.ExitView
import Whitefoot.StateProof.Exit
import Whitefoot.StateProof.CarriedOwed
import Whitefoot.StateProof.Invariant
import Whitefoot.StateProof.Compose
import Whitefoot.StateProof.Described
import Whitefoot.StateProof.Untouched
import Whitefoot.StateProof.RunConstants
import Whitefoot.CoverCheck
import Whitefoot.Carried
import Whitefoot.CarriedStatements
import Whitefoot.CarriedNames
import Whitefoot.CarriedProofs
import Whitefoot.CarriedLimit
import Whitefoot.CarriedLimitSearch
import Whitefoot.CarriedLimitPaths
import Whitefoot.CarriedLimitGraph
import Whitefoot.CarriedLimitFork
import Whitefoot.CarriedLimitLink
import Whitefoot.CarriedLimitDecide
import Whitefoot.CarriedLimitCompletion
import Whitefoot.CarriedLimitCosts
import Whitefoot.CarriedLimitProofs
import Whitefoot.DeclaredInvariants
import Whitefoot.DeclaredInvariantStatements
import Whitefoot.DeclaredInvariantProofs
import Whitefoot.StepShape
import Whitefoot.Confluence
import Whitefoot.Rearrange
import Whitefoot.Determinism
import Whitefoot.FairEnd
import Whitefoot.Walk
import Whitefoot.WalkSplit
import Whitefoot.WalkSafe
import Whitefoot.WalkChoice
import Whitefoot.Forget
import Whitefoot.ForgetProof
import Whitefoot.WalkClosure
import Whitefoot.MachineKey
import Whitefoot.MachineKeyProof
import Whitefoot.Levels
import Whitefoot.LevelsProof
import Whitefoot.FirstCaseProof.Fixed
import Whitefoot.WalkTests
import Whitefoot.OpenOrders
import Whitefoot.CertSetting
import Whitefoot.NamedStep
import Whitefoot.Certificate
import Whitefoot.CertStatements
import Whitefoot.CertProofs
import Whitefoot.Permission
import Whitefoot.Sharing
import Whitefoot.Concurrency
import Whitefoot.SourceViews
import Whitefoot.Arrivals
import Whitefoot.RootPlaces
import Whitefoot.StateWitness
import Whitefoot.ReadyArrivals
import Whitefoot.FirstCase
import Whitefoot.FirstCaseState
import Whitefoot.ObligationProblem.Theory
import Whitefoot.ObligationProblem.Leaf
import Whitefoot.ObligationProblem.Translate
import Whitefoot.ArrayRows
import Whitefoot.SecondCase
import Whitefoot.SecondCaseState
import Whitefoot.StateAnswers
import Whitefoot.StateAcceptance
import Whitefoot.SecondCaseBodies
import Whitefoot.SecondCaseStatements
import Whitefoot.SecondCaseProof.Parses
import Whitefoot.SecondCaseProof.Acceptance
import Whitefoot.SecondCaseWalk
import Whitefoot.SecondCaseOwnership
import Whitefoot.FirstCaseProbe
import Whitefoot.FirstCaseProof.Prelude
import Whitefoot.FirstCaseProof.Tokens
import Whitefoot.FirstCaseProof.Items
import Whitefoot.FirstCaseProof.Segments
import Whitefoot.FirstCaseProof.Give
import Whitefoot.FirstCaseProof.Refused
import Whitefoot.FirstCaseProof.Parses
import Whitefoot.FirstCaseProof.Joins
import Whitefoot.FirstCaseProof.Mutant
import Whitefoot.FirstCaseProof.Division
import Whitefoot.ConcurrencyLemmas
import Whitefoot.CleanupTransfers
import Whitefoot.ConcurrencyProof.Judgments
import Whitefoot.ConcurrencyProof.FrameReads
import Whitefoot.ConcurrencyProof.FrameRows
import Whitefoot.ConcurrencyProof.FrameObjects
import Whitefoot.ConcurrencyProof.FrameSites
import Whitefoot.ConcurrencyProof.HeldLive
import Whitefoot.ConcurrencyProof.Invariants
import Whitefoot.ConcurrencyProof.Guards
import Whitefoot.ConcurrencyProof.Holding
import Whitefoot.ConcurrencyProof.Separation
import Whitefoot.ConcurrencyProof.StrandOrder
import Whitefoot.ConcurrencyProof.StrandTrace
import Whitefoot.ConcurrencyProof.StateOrder
import Whitefoot.ConcurrencyProof.HandleOrder
import Whitefoot.ConcurrencyProof.RaceFree
import Whitefoot.ConcurrencyProof.Exchange
import Whitefoot.ConcurrencyProof.SerialLevels
import Whitefoot.ConcurrencyProof.SerialRows
import Whitefoot.ConcurrencyProof.SerialCalls
import Whitefoot.ConcurrencyProof.SerialPending
import Whitefoot.ConcurrencyProof.SerialLaunch
import Whitefoot.ConcurrencyProof.SerialJoin
import Whitefoot.ConcurrencyProof.SerialOthers
import Whitefoot.ConcurrencyProof.SerialBack
import Whitefoot.ConcurrencyProof.Serial
import Whitefoot.ConcurrencyProof.CleanupSteps
import Whitefoot.ConcurrencyProof.CleanupMachines
import Whitefoot.ConcurrencyProof.MemberSteps
import Whitefoot.ConcurrencyProof.Reorder
import Whitefoot.ConcurrencyProof.Observables
import Whitefoot.ConcurrencyProof.MemberHandles
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.ConcurrencyProof.MemberLineage.Locality
import Whitefoot.ConcurrencyProof.MemberLineage.Lifecycle
import Whitefoot.ConcurrencyProof.MemberLineage.Origins
import Whitefoot.ConcurrencyProof.MemberLineage.Lookup
import Whitefoot.ConcurrencyProof.MemberLineage.Launch
import Whitefoot.ConcurrencyProof.MemberLineage.Access
import Whitefoot.ConcurrencyProof.MemberLineage.Invariant
import Whitefoot.ConcurrencyProof.MemberLineage.Advance
import Whitefoot.ConcurrencyProof.MemberLineage.Ordinary
import Whitefoot.ConcurrencyProof.MemberLineage.Schedule
import Whitefoot.ConcurrencyProof.MemberLineage.Rows
import Whitefoot.ConcurrencyProof.MemberLineage.Frames
import Whitefoot.ConcurrencyProof.MemberLineage.Allocation
import Whitefoot.ConcurrencyProof.MemberLineage.Context
import Whitefoot.ConcurrencyProof.MemberLineage.InOrder
import Whitefoot.ConcurrencyProof.MemberLineage.Taken
import Whitefoot.ConcurrencyProof.MemberLineage.Controls
import Whitefoot.ConcurrencyProof.MemberLineage.Paths
import Whitefoot.ConcurrencyProof.MemberLineage.Divergence
import Whitefoot.ConcurrencyProof.MemberLineage.History
import Whitefoot.ConcurrencyProof.MemberLineage
import Whitefoot.ConcurrencyProof.MembersNeverWait
import Whitefoot.ConcurrencyProof.MemberPlaceSources
import Whitefoot.ConcurrencyProof.MemberOrdinaryMachine
import Whitefoot.ConcurrencyProof.MemberOrdinaryData
import Whitefoot.ConcurrencyProof.MemberOrdinaryPath
import Whitefoot.ConcurrencyProof.MemberOrdinaryStep
import Whitefoot.ConcurrencyProof.MemberOrdinaryModes
import Whitefoot.ConcurrencyProof.MemberOrdinaryLaunch
import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
import Whitefoot.ConcurrencyProof.MemberOrdinaryPlaces
import Whitefoot.ConcurrencyProof.MemberObjectPlaces
import Whitefoot.ConcurrencyProof.MemberPlaces
import Whitefoot.ConcurrencyProof.MemberRows
import Whitefoot.ConcurrencyProof.MemberPending
import Whitefoot.ConcurrencyProof.MemberTransfer
import Whitefoot.ConcurrencyProof.StorePut
import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.JoinWrites
import Whitefoot.ConcurrencyProof.JoinAvailable
import Whitefoot.ConcurrencyProof.StepEvents
import Whitefoot.ConcurrencyProof.LaunchAccesses
import Whitefoot.ConcurrencyProof.JoinReduce
import Whitefoot.ConcurrencyProof.ReplaySides
import Whitefoot.ConcurrencyProof.ReplayEntry
import Whitefoot.ConcurrencyProof.ReplayAccess
import Whitefoot.ConcurrencyProof.ReplaySteps
import Whitefoot.ConcurrencyProof.ReplayEffects
import Whitefoot.ConcurrencyProof.ReplayControl
import Whitefoot.ConcurrencyProof.ReplayPlaces
import Whitefoot.ConcurrencyProof.ReplayRows
import Whitefoot.ConcurrencyProof.ReplayKeep
import Whitefoot.ConcurrencyProof.ReplayTurn
import Whitefoot.ConcurrencyProof.ReplayMatch
import Whitefoot.ConcurrencyProof.ReplayEdits
import Whitefoot.ConcurrencyProof.MemberEdits
import Whitefoot.ConcurrencyProof.MemberParents
import Whitefoot.ConcurrencyProof.MemberRowRun
import Whitefoot.ConcurrencyProof.MemberRowControl
import Whitefoot.ConcurrencyProof.ReplayOwed
import Whitefoot.ConcurrencyProof.ObjectBirths
import Whitefoot.ConcurrencyProof.ReplayAdvance
import Whitefoot.ConcurrencyProof.SoloHeld
import Whitefoot.ConcurrencyProof.ReplayCleanup
import Whitefoot.ConcurrencyProof.ReplayRelease
import Whitefoot.ConcurrencyProof.ReplayChildWrites
import Whitefoot.ConcurrencyProof.ReplayStorage
import Whitefoot.ConcurrencyProof.JoinReplay
import Whitefoot.ConcurrencyProof.JoinStart
import Whitefoot.ConcurrencyProof.JoinPaths
import Whitefoot.ConcurrencyProof.JoinChildWalk
import Whitefoot.ConcurrencyProof.JoinChildSources
import Whitefoot.ConcurrencyProof.JoinChildLocal
import Whitefoot.ConcurrencyProof.JoinLaunchInputs
import Whitefoot.ConcurrencyProof.JoinSiblingsApart
import Whitefoot.ConcurrencyProof.SoloAccessesApart
import Whitefoot.ConcurrencyProof.JoinInputs
import Whitefoot.ConcurrencyProof.JoinObjects
import Whitefoot.ConcurrencyProof.ObjectRoots
import Whitefoot.ConcurrencyProof.ObjectEvents
import Whitefoot.ConcurrencyProof.ChildEventsFine
import Whitefoot.ConcurrencyProof.ChildEventsControl
import Whitefoot.ConcurrencyProof.ChildQueue
import Whitefoot.ConcurrencyProof.ChildObjectEvents
import Whitefoot.ConcurrencyProof.JoinObjectInputs
import Whitefoot.ConcurrencyProof.JoinFrozen
import Whitefoot.ConcurrencyProof.JoinWords
import Whitefoot.ConcurrencyProof.JoinSegments
import Whitefoot.ConcurrencyProof.JoinStorage
import Whitefoot.ConcurrencyProof.JoinOrder
import Whitefoot.ConcurrencyProof.MemberJoin
import Whitefoot.ConcurrencyProof.StepWalk
import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.ConcurrencyProof.MemberBirths
import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.ConcurrencyProof.OwnStep
import Whitefoot.ConcurrencyProof.FrameReach
import Whitefoot.ConcurrencyProof.StrandOrigins
import Whitefoot.ConcurrencyProof.StepActs
import Whitefoot.ConcurrencyProof.StepCounts
import Whitefoot.ConcurrencyProof.StrandSteps
import Whitefoot.ConcurrencyProof.StepOrders
import Whitefoot.ConcurrencyProof.StepKeeps
import Whitefoot.ConcurrencyProof.StepSquare
import Whitefoot.ConcurrencyProof.WordAccess
import Whitefoot.ConcurrencyProof.IndependentReads
import Whitefoot.ConcurrencyProof.FrameSample
import Whitefoot.ReadyArrivalsProof
import Whitefoot.FactsStep
import Whitefoot.FactsClosure
import Whitefoot.FirstCaseSchedules
import Whitefoot.FirstCaseProgress
import Whitefoot.FirstCaseWalk
import Whitefoot.FirstCaseSafety
import Whitefoot.WaitRestoration
import Whitefoot.WaitingChild
import Whitefoot.WaitingChildKept
import Whitefoot.RelayCase
import Whitefoot.RelayLevels
import Whitefoot.FirstCaseDivision
import Whitefoot.FirstCaseDivisionStuck
import Whitefoot.ReferentOperand
import Whitefoot.SyntaxProof.ReferentOperand
import Whitefoot.FirstCaseProof.DivisorRead
import Whitefoot.FirstCaseDivisionWalk
import Whitefoot.FirstCasePredicted
import Whitefoot.FirstCaseDivisionFacts
import Whitefoot.FirstCaseFacts
import Whitefoot.FirstCaseProof.FactsClosure
import Whitefoot.FirstCaseProof.DivisionClosure
import Whitefoot.FirstCaseWhole
import Whitefoot.SourceSites
import Whitefoot.OverlapCase
import Whitefoot.OverlapCaseWalk
import Whitefoot.OverlapCaseResults
import Whitefoot.OverlapStall
import Whitefoot.OverlapCaseProof.Judged
import Whitefoot.OverlapCaseProof.Parses
import Whitefoot.SourceSitesProof
import Whitefoot.SourceRowsProof
import Whitefoot.SourceArguments
import Whitefoot.OverlapCaseProof.Choice
import Whitefoot.PremiseForms
import Whitefoot.PremiseFormsProof
import Whitefoot.PremiseWalk
import Whitefoot.OverlapCasePremisesWalk
import Whitefoot.OverlapCasePremises
import Whitefoot.OverlapCaseTrees
import Whitefoot.ConcurrencyProof.MemberOtherSteps
import Whitefoot.ConcurrencyProof.MemberPrefixes
import Whitefoot.ConcurrencyProof.MemberPrefixInduction
import Whitefoot.ConcurrencyProof.MemberDefined
import Whitefoot.ConcurrencyProof.Theorems
import Whitefoot.Types
import Whitefoot.TypeArguments
import Whitefoot.ArgumentTable
import Whitefoot.PropertyTable
import Whitefoot.Summaries
import Whitefoot.Layout
import Whitefoot.Equality
import Whitefoot.Constants
import Whitefoot.Judgments
import Whitefoot.StatementsL3
import Whitefoot.TypeCells
import Whitefoot.Places
import Whitefoot.Ownership
import Whitefoot.References
import Whitefoot.Release
import Whitefoot.Realizes
import Whitefoot.WalkRealizes
import Whitefoot.Interface.Deref
import Whitefoot.Interface.Relations
import Whitefoot.Interface.Constructs
import Whitefoot.OwnStatements
import Whitefoot.OwnProofs.Store
import Whitefoot.OwnProofs.Common
import Whitefoot.OwnProofs.Strands
import Whitefoot.OwnProofs.ConstantsKept
import Whitefoot.OwnProofs.NodeAcceptance
import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.RowEdit
import Whitefoot.OwnProofs.RowEditAccess
import Whitefoot.OwnProofs.RowEditFacts
import Whitefoot.OwnProofs.RowEditClass
import Whitefoot.OwnProofs.RowEditEvents
import Whitefoot.OwnProofs.RowEditShares
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.SuffixOverlap
import Whitefoot.OwnProofs.Static
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.RowPrefixBindings
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.StatesApart
import Whitefoot.OwnProofs.RowBinding
import Whitefoot.OwnProofs.RowPrefixWindows
import Whitefoot.OwnProofs.RowPrefixes
import Whitefoot.OwnProofs.RowEstablished
import Whitefoot.OwnProofs.RowEntryHolder
import Whitefoot.OwnProofs.RowNext
import Whitefoot.OwnProofs.RowCreate
import Whitefoot.OwnProofs.RowKept
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.TargetIdentities
import Whitefoot.OwnProofs.SelectorIdentities
import Whitefoot.OwnProofs.KeySetCalls
import Whitefoot.OwnProofs.KeySetEdges
import Whitefoot.OwnProofs.KeySetEdits
import Whitefoot.OwnProofs.KeySetHeads
import Whitefoot.OwnProofs.RowKeyEdits
import Whitefoot.OwnProofs.RowKeySets
import Whitefoot.OwnProofs.RowComparison
import Whitefoot.OwnProofs.RowPopComparison
import Whitefoot.OwnProofs.RowPop
import Whitefoot.OwnProofs.RowLastBinding
import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.ExitStacks
import Whitefoot.OwnProofs.ExitExclusive
import Whitefoot.OwnProofs.ExitLabels
import Whitefoot.OwnProofs.ExitControls
import Whitefoot.OwnProofs.ExitWholeNames
import Whitefoot.OwnProofs.ExitRootKept
import Whitefoot.OwnProofs.ExitRowKept
import Whitefoot.OwnProofs.ExitGuards
import Whitefoot.OwnProofs.ExitBinderRows
import Whitefoot.OwnProofs.ExitBinderSet
import Whitefoot.OwnProofs.ExitStoreSame
import Whitefoot.OwnProofs.ExitControlSame
import Whitefoot.OwnProofs.ExitScopeOwn
import Whitefoot.OwnProofs.ExitRowAcc
import Whitefoot.OwnProofs.ExitPr
import Whitefoot.OwnProofs.ExitDests
import Whitefoot.OwnProofs.ExitHoldBase
import Whitefoot.OwnProofs.ExitHoldPend
import Whitefoot.OwnProofs.ExitHoldWait
import Whitefoot.OwnProofs.ExitHoldHead
import Whitefoot.OwnProofs.ExitHoldRow
import Whitefoot.OwnProofs.ExitHoldEnd
import Whitefoot.OwnProofs.ExitHoldCall
import Whitefoot.OwnProofs.ExitHolding
import Whitefoot.OwnProofs.ExitActs
import Whitefoot.OwnProofs.HoldingChanges
import Whitefoot.OwnProofs.ExitRoots
import Whitefoot.OwnProofs.ExitQueue
import Whitefoot.OwnProofs.ExitPending
import Whitefoot.OwnProofs.ExitTrace
import Whitefoot.OwnProofs.ExitLanding
import Whitefoot.OwnProofs.FrameKept
import Whitefoot.OwnProofs.FrameSteps
import Whitefoot.OwnProofs.ExitFrames
import Whitefoot.OwnProofs.ExitHistory
import Whitefoot.OwnProofs.StrandLocal
import Whitefoot.OwnProofs.StackLocal
import Whitefoot.OwnProofs.ExitSeparate
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.LiveSelectors
import Whitefoot.OwnProofs.ValidRootsLive
import Whitefoot.OwnProofs.ReleaseWork
import Whitefoot.OwnProofs.RowOwners
import Whitefoot.OwnProofs.StackNext
import Whitefoot.OwnProofs.Exits
import Whitefoot.OwnProofs.Owed
import Whitefoot.OwnProofs.PendingObjectsEnded
import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.OwedBinding
import Whitefoot.OwnProofs.OwedNoStore
import Whitefoot.OwnProofs.OwedRelease
import Whitefoot.OwnProofs.OwedObject
import Whitefoot.OwnProofs.OwedRetire
import Whitefoot.OwnProofs.Calls
import Whitefoot.OwnProofs.StaticAccesses
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.CallAccess
import Whitefoot.OwnProofs.CallFill
import Whitefoot.OwnProofs.CallPosition
import Whitefoot.OwnProofs.CallProjection
import Whitefoot.OwnProofs.CallReplay
import Whitefoot.OwnProofs.CallEntry
import Whitefoot.OwnProofs.CallHistory
import Whitefoot.OwnProofs.CallWaits
import Whitefoot.OwnProofs.CallReturn
import Whitefoot.OwnProofs.CallSteps
import Whitefoot.OwnProofs.StackOrder
import Whitefoot.OwnProofs.RowEntries
import Whitefoot.OwnProofs.RowTailSelections
import Whitefoot.OwnProofs.RowEntriesApart
import Whitefoot.OwnProofs.RowEntriesTyped
import Whitefoot.OwnProofs.SlotFilled
import Whitefoot.OwnProofs.RowOccupied
import Whitefoot.OwnProofs.FormedFit
import Whitefoot.OwnProofs.RowWrites
import Whitefoot.OwnProofs.RowFormed
import Whitefoot.OwnProofs.SlotOfFit
import Whitefoot.OwnProofs.WriteSource
import Whitefoot.OwnProofs.EntryOccupancy
import Whitefoot.OwnProofs.StoreEdits
import Whitefoot.OwnProofs.RowEdits
import Whitefoot.OwnProofs.RowOuterEntry
import Whitefoot.OwnProofs.RowShares
import Whitefoot.OwnProofs.RowInvalidation
import Whitefoot.OwnProofs.RowHeldFit
import Whitefoot.OwnProofs.RowFits
import Whitefoot.OwnProofs.RowDests
import Whitefoot.OwnProofs.StatementBindingsTyped
import Whitefoot.OwnProofs.OpenStateRootTyped
import Whitefoot.OwnProofs.RowFormedStep
import Whitefoot.OwnProofs.CallCover
import Whitefoot.OwnProofs.StructuralRow
import Whitefoot.OwnProofs.Narrowing
import Whitefoot.OwnProofs.FitEdit
import Whitefoot.OwnProofs.RowReads
import Whitefoot.OwnProofs.RowKeeps
import Whitefoot.OwnProofs.RowShape
import Whitefoot.OwnProofs.RowSelection
import Whitefoot.OwnProofs.RowBoundary
import Whitefoot.OwnProofs.Waiting
import Whitefoot.OwnProofs.WaitingCreate
import Whitefoot.OwnProofs.Aliasing
import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.Resolution
import Whitefoot.OwnProofs.OccupiedSlots
import Whitefoot.OwnProofs.RangeLength
import Whitefoot.OwnProofs.DistinctReleases
import Whitefoot.OwnProofs.OccupiedReleases
import Whitefoot.OwnProofs.WalkOrder
import Whitefoot.OwnProofs.Handles
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.ReleaseWalks
import Whitefoot.OwnProofs.HandleCount
import Whitefoot.OwnProofs.StrandJoins
import Whitefoot.OwnProofs.ReturnPlaces
import Whitefoot.OwnProofs.HandleMoves
import Whitefoot.OwnProofs.StrandCount
import Whitefoot.OwnProofs.CountRows
import Whitefoot.OwnProofs.CountControls
import Whitefoot.OwnProofs.CountReturns
import Whitefoot.OwnProofs.CountSteps
import Whitefoot.Reachability
import Whitefoot.OwnProofs.TerminalHandles
import Whitefoot.OwnProofs.HandlesAtEnd
import Whitefoot.OwnProofs.StateOrigins
import Whitefoot.OwnProofs.StateLanding
import Whitefoot.OwnProofs.StateRuns
import Whitefoot.OwnProofs.StateHeld
import Whitefoot.OwnProofs.ReferenceNames
import Whitefoot.OwnProofs.OpenBelow
import Whitefoot.OwnProofs.WaitingWrites
import Whitefoot.OwnProofs.WaitingKept
import Whitefoot.OwnProofs.Suspended
import Whitefoot.OwnProofs.RowControl
import Whitefoot.OwnProofs.RowStatements
import Whitefoot.OwnProofs.StartStep
import Whitefoot.OwnProofs.ShareStep
import Whitefoot.OwnProofs.OtherStrands
import Whitefoot.OwnProofs.RowStepsAgree
import Whitefoot.OwnProofs.UpdateTarget
import Whitefoot.OwnProofs.UpdateReturn
import Whitefoot.OwnProofs.OpenStateShaped
import Whitefoot.OwnProofs.SharesKept
import Whitefoot.OwnProofs.WaitingValid
import Whitefoot.OwnProofs.OtherSteps
import Whitefoot.OwnProofs.SharesBound
import Whitefoot.OwnProofs.SharesReached
import Whitefoot.OwnProofs.CountedRuns
import Whitefoot.OwnProofs.StepShares
import Whitefoot.OwnProofs.StepSharesBinds
import Whitefoot.OwnProofs.StepSharesCalls
import Whitefoot.OwnProofs.StepSharesOwed
import Whitefoot.OwnProofs.SavedKeys
import Whitefoot.OwnProofs.StepSharesReturns
import Whitefoot.OwnProofs.StepSharesWaits
import Whitefoot.OwnProofs.ReturnStep
import Whitefoot.OwnProofs.EntryKeySets
import Whitefoot.OwnProofs.RowAgrees
import Whitefoot.Numeric
import Whitefoot.Float
import Whitefoot.Ops
import Whitefoot.OpLayout
import Whitefoot.OpFacts
import Whitefoot.OpRows
import Whitefoot.OpRowsFloat
import Whitefoot.OpWindows
import Whitefoot.OpTable
import Whitefoot.OpMeaning
import Whitefoot.OpJudgments
import Whitefoot.ExchangeOf
import Whitefoot.OpStatements
import Whitefoot.OpProof.Common
import Whitefoot.OpProof.DomainFailure
import Whitefoot.OpProof.Groups
import Whitefoot.OpProof.Hull
import Whitefoot.OpProof.FactsExact
import Whitefoot.OpProof.FactsOther
import Whitefoot.OpProof.Values
import Whitefoot.OpProof.Rounding
import Whitefoot.OpProof.Accumulate
import Whitefoot.OpProof.WindowFacts
import Whitefoot.PartUpdates
import Whitefoot.OpProof.Windows
import Whitefoot.OpProof.Singles
import Whitefoot.OpProof.Compose
import Whitefoot.Interfaces
import Whitefoot.Boundary
import Whitefoot.RelLink
import Whitefoot.Graph
import Whitefoot.Effects
import Whitefoot.Calls
import Whitefoot.Match
import Whitefoot.Judge
import Whitefoot.Host
import Whitefoot.Realize
import Whitefoot.Renaming
import Whitefoot.CallStatements
import Whitefoot.Problem
import Whitefoot.Theory
import Whitefoot.Derivation
import Whitefoot.DerivationStatements
import Whitefoot.DerivationProof.Affine
import Whitefoot.DerivationProof.Solve
import Whitefoot.DerivationProof.FM
import Whitefoot.DerivationProof.Theory
import Whitefoot.DerivationProof.Elaborate
import Whitefoot.DerivationProof.Decide
import Whitefoot.DerivationProof.Choice
import Whitefoot.DerivationProof.Setwise
import Whitefoot.DerivationProof.Compose
import Whitefoot.ObligationProblem.TheoryProof
import Whitefoot.ObligationProblem.LeafProof
import Whitefoot.ObligationProblem.TermProof
import Whitefoot.ObligationProblem.RelProof
import Whitefoot.ObligationProblem.MeasureProof
import Whitefoot.ObligationProblem.Interp
import Whitefoot.ObligationProblem.KeptProof
import Whitefoot.ObligationProblem.ModelProof
import Whitefoot.ObligationProblem.SameProof
import Whitefoot.ObligationProblem.FactProof
import Whitefoot.ObligationProblem.ClauseProof
import Whitefoot.ObligationProblem.ValuesProof
import Whitefoot.ObligationProblem.Derives
import Whitefoot.ObligationProblem.DerivesProof
import Whitefoot.HeaderIdentities
import Whitefoot.StateProof.Identities
import Whitefoot.StateProof.HeaderAnswers
import Whitefoot.StateProof.Measures
import Whitefoot.Modules.View
import Whitefoot.Modules.Written
import Whitefoot.Modules.Graph
import Whitefoot.Modules.Selection
import Whitefoot.Modules.Inventory
import Whitefoot.Modules.Resolution
import Whitefoot.Modules.Correspondence
import Whitefoot.Modules.Composition
import Whitefoot.Modules.Statements
import Whitefoot.Modules.Acyclic
import Whitefoot.Modules.ClosedWorld
import Whitefoot.Modules.HeapComponents
import Whitefoot.Modules.GraphFacts
import Whitefoot.Modules.ScopedReads
import Whitefoot.Modules.Locality
import Whitefoot.Modules.ResolutionProof
import Whitefoot.Modules.CompositionProof
import Whitefoot.Names
import Whitefoot.TypeShapes
import Whitefoot.BindingKeys
import Whitefoot.ArgumentReader
import Whitefoot.Declarations
import Whitefoot.Typing
import Whitefoot.Generics
import Whitefoot.WrittenArguments
import Whitefoot.WrittenGraph
import Whitefoot.TypeLayers
import Whitefoot.LayoutSearch
import Whitefoot.LayoutReports
import Whitefoot.Chapter6
import Whitefoot.ModuleInputs
import Whitefoot.TypeProof.Domains
import Whitefoot.TypeProof.SourceFormat
import Whitefoot.TypeProof.Expansion
import Whitefoot.TypeProof.ArgumentScopes
import Whitefoot.TypeProof.NominalOrigins
import Whitefoot.TypeProof.Dependencies
import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.ArgumentTable
import Whitefoot.TypeProof.ArgumentExpansion
import Whitefoot.TypeProof.ArgumentReplay
import Whitefoot.TypeProof.ArgumentHeads
import Whitefoot.TypeProof.ArgumentOccurrences
import Whitefoot.TypeProof.ArgumentBindings
import Whitefoot.TypeProof.ArgumentCallables
import Whitefoot.TypeProof.ArgumentSlices
import Whitefoot.TypeProof.ArgumentLists
import Whitefoot.TypeProof.ArgumentInduction
import Whitefoot.TypeProof.ArgumentTraces
import Whitefoot.TypeProof.ArgumentStream
import Whitefoot.TypeProof.ArgumentChildren
import Whitefoot.TypeProof.ArgumentItems
import Whitefoot.TypeProof.ArgumentConstForms
import Whitefoot.TypeProof.ArgumentRawForms
import Whitefoot.TypeProof.ArgumentSignatureForms
import Whitefoot.TypeProof.ArgumentPositions
import Whitefoot.TypeProof.ArgumentRoots
import Whitefoot.TypeProof.ArgumentRows
import Whitefoot.TypeProof.ArgumentReaders
import Whitefoot.TypeProof.ArgumentReferents
import Whitefoot.TypeProof.ArgumentParameters
import Whitefoot.TypeProof.ArgumentWitnesses
import Whitefoot.TypeProof.ApplicationReports
import Whitefoot.TypeProof.ApplicationHeaders
import Whitefoot.TypeProof.ApplicationDirect
import Whitefoot.TypeProof.ApplicationConstructions
import Whitefoot.TypeProof.ApplicationOrigins
import Whitefoot.TypeProof.ApplicationPositions
import Whitefoot.TypeProof.ApplicationTrace
import Whitefoot.TypeProof.ApplicationChecks
import Whitefoot.TypeProof.ArgumentKinds
import Whitefoot.TypeProof.ArgumentHeaders
import Whitefoot.TypeProof.ConstructionHeaders
import Whitefoot.TypeProof.ArgumentParamScopes
import Whitefoot.TypeProof.ArgumentFunctionKinds
import Whitefoot.TypeProof.ArgumentTypes
import Whitefoot.TypeProof.ArgumentComposition
import Whitefoot.TypeProof.SelectedArguments
import Whitefoot.TypeProof.SelectedItems
import Whitefoot.TypeProof.SelectedNames
import Whitefoot.TypeProof.Sources
import Whitefoot.TypeProof.Execution
import Whitefoot.TypeProof.Storage
import Whitefoot.Chapter6Statements
import Whitefoot.TypeProof.SelectedCalls
import Whitefoot.TypeProof.ConstArgs
import Whitefoot.TypeProof.ConstSources
import Whitefoot.TypeProof.Interface
import Whitefoot.TypeProof.FixedPoint
import Whitefoot.TypeProof.Closure
import Whitefoot.TypeProof.ClosureWalk
import Whitefoot.TypeProof.InstanceChecks
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.BindingTable
import Whitefoot.TypeProof.ApplicationItems
import Whitefoot.TypeProof.BindingApplications
import Whitefoot.TypeProof.ExpansionMemo
import Whitefoot.TypeProof.ArgumentResolution
import Whitefoot.TypeProof.ArgumentProjection
import Whitefoot.TypeProof.EntryRows
import Whitefoot.TypeProof.EntryVisits
import Whitefoot.TypeProof.EntryReports
import Whitefoot.TypeProof.EntryComposition
import Whitefoot.TypeProof.RequestCoverage
import Whitefoot.TypeProof.Subscripts
import Whitefoot.TypeProof.Segments
import Whitefoot.TypeProof.Typing
import Whitefoot.TypeProof.Roots
import Whitefoot.TypeProof.RootBoundary
import Whitefoot.TypeProof.RootReceivers
import Whitefoot.TypeProof.RootProjection
import Whitefoot.TypeProof.RootRows
import Whitefoot.TypeProof.ValueSources
import Whitefoot.TypeProof.RootValues
import Whitefoot.TypeProof.RootFields
import Whitefoot.TypeProof.TypingState
import Whitefoot.TypeProof.TypingPrefix
import Whitefoot.TypeProof.ScopeTypes
import Whitefoot.TypeProof.Constants
import Whitefoot.TypeProof.ReadCongruence
import Whitefoot.TypeProof.ViewHeaders
import Whitefoot.TypeProof.ViewResolution
import Whitefoot.TypeProof.ViewSlots
import Whitefoot.TypeProof.ViewValues
import Whitefoot.TypeProof.Views
import Whitefoot.TypeProof.EntryCongruence
import Whitefoot.TypeProof.EntryViews
import Whitefoot.TypeProof.EntryChecks
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.GraphPaths
import Whitefoot.ExpansionLimit
import Whitefoot.ExpansionLimitStatements
import Whitefoot.TypeProof.ExpansionTable
import Whitefoot.TypeProof.ExpansionLimit
import Whitefoot.TypeProof.GraphSites
import Whitefoot.TypeProof.GraphEdges
import Whitefoot.TypeProof.ExpansionCover
import Whitefoot.TypeProof.Graph
import Whitefoot.TypeProof.EntryRequestTransport
import Whitefoot.TypeProof.Cells
import Whitefoot.TypeProof.Instances
import Whitefoot.TypeProof.WrittenCycles
import Whitefoot.TypeProof.BindingCycles
import Whitefoot.TypeProof.WrittenUses
import Whitefoot.TypeProof.Generated
import Whitefoot.TypeProof.Calls
import Whitefoot.TypeProof.Names
import Whitefoot.TypeProof.ModuleVerdicts
import Whitefoot.TypeProof.ReportModules
import Whitefoot.TypeProof.ReportStages
import Whitefoot.TypeProof.ModuleReports
import Whitefoot.TypeProof.Interfaces
import Whitefoot.TypeProof.ExpansionFuel
import Whitefoot.TypeProof.ExpansionSteps
import Whitefoot.TypeProof.ExpansionReads
import Whitefoot.TypeProof.ExpansionRuns
import Whitefoot.TypeProof.ModuleEnvironments
import Whitefoot.TypeProof.InputInventory
import Whitefoot.TypeProof.InputTables
import Whitefoot.TypeProof.InputRecords
import Whitefoot.TypeProof.InputTyping
import Whitefoot.TypeProof.InputReads
import Whitefoot.TypeProof.InputFound
import Whitefoot.TypeProof.ElabProducts
import Whitefoot.TypeProof.InputElab
import Whitefoot.TypeProof.InputScopes
import Whitefoot.TypeProof.InputParams
import Whitefoot.TypeProof.InputNominals
import Whitefoot.TypeProof.InputFields
import Whitefoot.TypeProof.InputGroups
import Whitefoot.TypeProof.InputExpand
import Whitefoot.TypeProof.InputHeaders
import Whitefoot.TypeProof.InputDecl
import Whitefoot.TypeProof.InputCalls
import Whitefoot.TypeProof.RecursionGraph
import Whitefoot.TypeProof.RecursionReads
import Whitefoot.TypeProof.RecursionSources
import Whitefoot.TypeProof.ExpansionModules
import Whitefoot.TypeProof.ExpansionPasses
import Whitefoot.TypeProof.InputDeclState
import Whitefoot.TypeProof.InputDeclReports
import Whitefoot.TypeProof.InputArgumentReports
import Whitefoot.TypeProof.InputArgumentBindings
import Whitefoot.TypeProof.InputArgumentRoots
import Whitefoot.TypeProof.InputArgumentApplications
import Whitefoot.TypeProof.InputArgumentEntries
import Whitefoot.TypeProof.InputArgumentTypes
import Whitefoot.TypeProof.InputArgumentRefine
import Whitefoot.TypeProof.InputArgumentCompose
import Whitefoot.TypeProof.InputConstants
import Whitefoot.TypeProof.InputConstSlots
import Whitefoot.TypeProof.InputQuestionInventory
import Whitefoot.TypeProof.InputQuestionReads
import Whitefoot.TypeProof.InputQuestionScope
import Whitefoot.TypeProof.InputPlacement
import Whitefoot.TypeProof.InputDeclCompose
import Whitefoot.TypeProof.ModuleInputCompose
import Whitefoot.TypeProof.InitializerValues
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.ModuleInputView
import Whitefoot.TypeProof.ModuleLookups
import Whitefoot.TypeProof.ModuleOperations
import Whitefoot.TypeProof.ModuleFields
import Whitefoot.TypeProof.Finite
import Whitefoot.TypeProof.Subst
import Whitefoot.TypeProof.Rows
import Whitefoot.TypeProof.ArgumentColumns
import Whitefoot.TypeProof.ArgumentEncoding
import Whitefoot.TypeProof.Arguments
import Whitefoot.TypeProof.Placement
import Whitefoot.TypeProof.Values
import Whitefoot.TypeProof.FullTypes
import Whitefoot.TypeProof.ReaderTransport
import Whitefoot.TypeProof.ElaboratedShapes
import Whitefoot.TypeProof.Shapes
import Whitefoot.TypeProof.PartTypes
import Whitefoot.TypeProof.Capabilities
import Whitefoot.TypeProof.Layout
import Whitefoot.TypeProof.Release
import Whitefoot.TypeProof.InstanceFiniteness
import Whitefoot.TypeProof.PartsWalk
import Whitefoot.TypeProof.EntryConsts
import Whitefoot.TypeProof.ConstApplications
import Whitefoot.TypeProof.WrittenConsts
import Whitefoot.TypeProof.RootArguments
import Whitefoot.TypeProof.ConstsTraced
import Whitefoot.TypeProof.ConstPaths
import Whitefoot.TypeProof.ForwardedTokens
import Whitefoot.TypeProof.ConstPositions
import Whitefoot.TypeProof.ConstExpansions
import Whitefoot.TypeProof.ConstReceivers
import Whitefoot.TypeProof.FunctionChecks
import Whitefoot.TypeProof.RootInstances
import Whitefoot.TypeProof.RootCycles
import Whitefoot.TypeProof.Cycles
import Whitefoot.TypeProof.CycleReports
import Whitefoot.TypeProof.ModuleTables
import Whitefoot.TypeProof.InputOrder
import Whitefoot.TypeProof.ModuleTableInputs
import Whitefoot.TypeProof.CycleRoutes
import Whitefoot.TypeProof.CycleFields
import Whitefoot.TypeProof.CycleSearch
import Whitefoot.TypeProof.BoundaryConsts
import Whitefoot.TypeProof.BoundaryDecode
import Whitefoot.TypeProof.BoundaryGroups
import Whitefoot.TypeProof.BoundaryNames
import Whitefoot.TypeProof.BoundaryRoots
import Whitefoot.TypeProof.BoundaryScopes
import Whitefoot.TypeProof.BoundarySlots
import Whitefoot.TypeProof.BoundaryTypes
import Whitefoot.TypeProof.ViewSources
import Whitefoot.TypeProof.SourceTokens
import Whitefoot.TypeProof.ConstNames
import Whitefoot.StuckOwners
import Whitefoot.Attempts
import Whitefoot.StopStatements
import Whitefoot.OwnProofs.AttemptsRealized
import Whitefoot.OwnProofs.TransferArguments
import Whitefoot.OwnProofs.RowPart
import Whitefoot.OwnProofs.FirstAccess
import Whitefoot.OwnProofs.PartRows
import Whitefoot.OwnProofs.ObjectWalks
import Whitefoot.OwnProofs.Stops
import Whitefoot.OwnProofs.RowStops
import Whitefoot.OwnProofs.HandleStops
import Whitefoot.TargetLayout
import Whitefoot.Safety
import Whitefoot.SafetyMachine
import Whitefoot.SafetyPremises
import Whitefoot.SafetyProof
import Whitefoot.TypeProof.PreludeSignatures

/-!
The model of the redesigned specification in `spec/next/`, one part per
chapter (`research/investigations/spec-redesign/SKELETON.md`, "The Lean
model"). Part L1 is the machine of chapter 2 and its interpreter; part L2
the lexical structure, the grammar and the construct table of chapters 3
and 4, with the proofs of its statements under `SyntaxProof/`. Its
`ReferentOperand.lean` connects an infix row's second operand to the state
root read at a Domain failure (`OpProof/DomainFailure.lean`), with the
division examples in `FirstCaseProof/DivisorRead.lean`. Part L3 covers the
types of chapter 6, the type property table, layout ceilings, value equality
and const items, with its shared proof interface and the proofs of its
statements under `TypeProof/`;
part L4 the places, ownership,
releases and references of chapter 7, with what it gives the construct table
and the relation language under `Interface/` and its proofs, one file per
block or part of a block, under `OwnProofs/`; part L5 the operation table of
chapter 8, its rows as functions of L1's values, their result facts read in
L7's relations, and the judgments of operations, subscripts, conditions,
measures and window operations, with the proofs of its statements under
`OpProof/`; part L6 chapter 9's calls, effect rows, recursion and tail
calls, forwarding and host execution events, with the host call layer of
appendix B; part L7 the relation language of chapter 10,
read on L1's values and places, with what other chapters give it collected
in `RelSetting` and `PlaceCtx`, its proofs in `RelReads.lean`,
`RelFrames.lean` and `RelProofs.lean`, and `RelRead` reading it off L2's
derivation tree; part L8 the checker's state of chapter 11, its fact sources,
joins, loop headers and call continuations, whose facts are L7's relations and
which fills L7's `Derivation` with its states and what they describe, with
what other parts give it collected in `StateSetting`, the symbolic code of a
source read beside the construct table's rows (`StateSource.lean`,
`StateSourceEdges.lean`, `StateSourceCode.lean`), with what typing and the
declarations give it collected in `SourceStateParams`, the statement
that an execution's arrivals are, machine by machine, the strands that
execute a row next (`ReadyArrivals.lean`, proved in
`ReadyArrivalsProof.lean`), the check of those strands' cover at one machine
(`FactsStep.lean`, with the valuation of `StateWitness.lean`), and the
closure that runs it once at each distinct key an execution reaches, which,
when the kernel finds it true, proves cover of every execution
(`FactsClosure.lean`); part L9 the one
derivation of chapter 11, its ceilings and the redundancy basis
(`Problem.lean`, `Theory.lean`, `Derivation.lean`), with the proofs of its
statements under `DerivationProof/`; part L10 chapter 11's certificates, with
what the state, the derivation and the types give them collected in
`CertSetting` and `Scope`; part L11 the invariants a type carries, which fill
L7's `Carried` and `carries`, with its proofs in `CarriedNames.lean` and
`CarriedProofs.lean`; part L12 the judgments and statements of chapter 12,
concurrency and overlap permission, with the statements its proofs share in
`ConcurrencyLemmas.lean`, those about object cleanup that moves between
strands in `CleanupTransfers.lean`, and one file for each block of those
proofs under `ConcurrencyProof/`. Part L13 covers chapter 5's module graph, packages,
module verdicts and composition in `Modules/`. Appendix A's declarations
come from `Prelude.decls` in `Types.lean` and the function records in
`Prelude/Records.lean`. `Prelude/Boundary.lean` instantiates them and
`Prelude/Supplied.lean` links the resulting calls to machine rows.
`Sparse.lean` proves stability of map entries. `Prelude/Maps.lean` and
`Prelude/MapRows.lean` give key-set and scan behavior, including the
inputs an execution can choose. Part L14 covers chapter 1's safety
statement and STOR-6. `Safety.lean` states the three theorems for every
program, over a reader that gives each chapter's view of it, with the trusted
base they rest on. `SafetyPremises.lean` lists what each chapter's statements
still take, `StuckOwners.lean` the part that excludes each stuck reason, and
`SafetyProof.lean` proves that the chapters' statements give the three
theorems for an entry that takes nothing. `SafetyMachine.lean` proves what
the machine alone gives them, and `TargetLayout.lean` states what target
qualification gives [STOR-6]. The statement was first made of one program,
`tests/programs/bound_context_block_end.wf`
(`FirstCase.lean`), whose judgments read the views of `SourceViews.lean` and
whose arrivals are those of `Arrivals.lean` and whose symbolic code is
`FirstCaseState.lean`'s, with the kernel's checks of
that program in `FirstCaseProbe.lean`, the proof of its two schedules in
`FirstCaseSchedules.lean`, its other proofs under `FirstCaseProof/`,
`FairEnd.lean`'s facts of where a fair execution ends, which its progress
reads in `FirstCaseProgress.lean`, the walk of every interleaving in
`Walk.lean`, which, when the kernel finds it true, proves its tests of every
execution under its environment, and, with every order open and `envFree`
among its tests, under every environment, and of every fair execution where
it ends, with `WalkSafe.lean`'s `walk_safe`, which gathers what such a walk
proves of stuck strands and ends; the kernel's walk of that program in
`FirstCaseWalk.lean`, from which its safety, its ends and the absence of a
stop where all wait are proved in `FirstCaseSafety.lean` and its progress in
`FirstCaseProgress.lean`; and two variants of that program whose started
context divides by the shared state, with and without its atomic
statement's guard (`FirstCaseDivision.lean`), whose schedules are proved in
`FirstCaseDivisionStuck.lean` and whose guarded one's safety, by a walk, in
`FirstCaseDivisionWalk.lean`, with each variant's bytes deriving its tree
proved in `FirstCaseProof/Division.lean` and OP-17's judgment of each
variant's division, read from its state there, in
`FirstCaseDivisionFacts.lean`, and the first case's facts in
`FirstCaseFacts.lean`. The two kernel proofs in `FirstCaseProof/FactsClosure.lean`
and `FirstCaseProof/DivisionClosure.lean` establish coverage for the first case
and the guarded variant. `FirstCaseWhole.lean` joins these results.
`RelayCase.lean` is a second program whose root context meets a started
context waiting at its guard, there in two frames. The kernel takes each of
its distinct machines once, level by level (`Levels.lean`, sound by
`LevelsProof.lean`), in `RelayLevels.lean`, and `WaitingChildKept.lean` proves
of both programs that the root context's steps keep the waiting context.

The first case of automatic overlap is
`tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf`
(`OverlapCase.lean`), whose overlap site the judgment of [PAR-1] derives from
its tree in `SourceSites.lean`, with `WalkChoice.lean`, whose
`walk_safe_choice` carries a walk under one choice at a site to every
environment that chooses alike there, the walks of every interleaving of the
case under both choices and of its source in order in
`OverlapCaseWalk.lean`, with the tests of machines of `WalkTests.lean`, and
what its executions do proved from them in `OverlapCaseResults.lean`; its
acceptance, its site, its two controls' refusal and two premises of part L12
at its code are proved under `OverlapCaseProof/`, those premises for every
code with sites from a source in `SourceSitesProof.lean`. For the same codes
`SourceRowsProof.lean` proves that starts pass only values and that sites
list no cells, settling both premises about accumulated cells.
`SourceArguments.lean` proves that both launches preserve statement order
and each member evaluates its arguments as its ordinary source call does.
`OverlapStall.lean` compares executions when the first member loops.
`WalkClosure.lean` covers every prefix using the step lemma of
`ForgetProof.lean` to set aside internal events and strand step counts.
Part L12's premises of each machine on that case: a finite check of each
premise in `PremiseForms.lean`, each sound by `PremiseFormsProof.lean`, a
walk of them carried to every environment by `PremiseWalk.lean`, the
kernel's walks of the case with them in `OverlapCasePremisesWalk.lean`, the
premises proved in `OverlapCasePremises.lean` and the statements that take
them applied to the case in `OverlapCaseTrees.lean`. The second whole
program, `tests/conformance/cases/op4-pos-subscript-bound-by-caller-requirement.wf`,
whose subscript through a reference only its callee's requirement bounds,
is read by the rows in `SecondCase.lean`, by part L8's symbolic code in
`SecondCaseState.lean`, with the derivation of `ObligationProblem/Derives.lean`,
and as chapter 7's bodies in `SecondCaseBodies.lean`. The bodies give the
indexed accesses for chapter 8's OP-4 judgment. Part L8's states answer
the questions at each node (`StateAnswers.lean`). `StateAcceptance.lean`
checks requirements at chapter 9's calls. `SecondCaseStatements.lean`
combines the judgments and states what the three readings are to meet.
`SecondCaseProof/Parses.lean` proves the parses with and without the
requirement. `SecondCaseProof/Acceptance.lean` proves that the program
passes and that removing the requirement loses only the write's bound.
`SecondCaseWalk.lean` proves safety, exit status and coverage of every
ready frame for the construct rows, carrying the call results and arrival
records along the walk.
`SecondCaseOwnership.lean` proves the bridge from covered arrivals to
ownership answers and applies chapter 7's statements to a realization.
`Whitefoot/coverage.txt` lists what each part covers, and
`Whitefoot/theorems.txt` its statements and which are proved.
`RaceByEvents.lean`, proof machinery over L1's traces that formalizes no
sentence, serves part L14's first case: a check of races by events that
misses none `races` finds, and the race of a prefix of a trace.
-/
