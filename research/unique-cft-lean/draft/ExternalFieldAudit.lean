import UniqueCFT.Lattice.ExternalField.Band
import UniqueCFT.Lattice.ExternalField.BandAmplify
import UniqueCFT.Lattice.ExternalField.BandArray
import UniqueCFT.Lattice.ExternalField.BandChain
import UniqueCFT.Lattice.ExternalField.BandCost
import UniqueCFT.Lattice.ExternalField.BandDecay
import UniqueCFT.Lattice.ExternalField.BandExponent
import UniqueCFT.Lattice.ExternalField.BandHit
import UniqueCFT.Lattice.ExternalField.BandInput
import UniqueCFT.Lattice.ExternalField.BandMeasurable
import UniqueCFT.Lattice.ExternalField.BandPower
import UniqueCFT.Lattice.ExternalField.Bias
import UniqueCFT.Lattice.ExternalField.BulkArray
import UniqueCFT.Lattice.ExternalField.BulkReport
import UniqueCFT.Lattice.ExternalField.Chain
import UniqueCFT.Lattice.ExternalField.Comparison
import UniqueCFT.Lattice.ExternalField.Conditional
import UniqueCFT.Lattice.ExternalField.Conditioning
import UniqueCFT.Lattice.ExternalField.Contract
import UniqueCFT.Lattice.ExternalField.ContractIntact
import UniqueCFT.Lattice.ExternalField.ContractLaw
import UniqueCFT.Lattice.ExternalField.ContractOdds
import UniqueCFT.Lattice.ExternalField.ContractSum
import UniqueCFT.Lattice.ExternalField.Cover
import UniqueCFT.Lattice.ExternalField.Critical
import UniqueCFT.Lattice.ExternalField.Disagreement
import UniqueCFT.Lattice.ExternalField.DisagreementBand
import UniqueCFT.Lattice.ExternalField.Double
import UniqueCFT.Lattice.ExternalField.Family
import UniqueCFT.Lattice.ExternalField.Ghost
import UniqueCFT.Lattice.ExternalField.LocalField
import UniqueCFT.Lattice.ExternalField.LocalProduct
import UniqueCFT.Lattice.ExternalField.LocalScreening
import UniqueCFT.Lattice.ExternalField.MeanBand
import UniqueCFT.Lattice.ExternalField.MeanChain
import UniqueCFT.Lattice.ExternalField.MiddleBand
import UniqueCFT.Lattice.ExternalField.MiddleSurface
import UniqueCFT.Lattice.ExternalField.PairedInput
import UniqueCFT.Lattice.ExternalField.Partition
import UniqueCFT.Lattice.ExternalField.Patch
import UniqueCFT.Lattice.ExternalField.PinFactor
import UniqueCFT.Lattice.ExternalField.PinnedAverage
import UniqueCFT.Lattice.ExternalField.PinnedEvent
import UniqueCFT.Lattice.ExternalField.PinnedLower
import UniqueCFT.Lattice.ExternalField.PinnedProduct
import UniqueCFT.Lattice.ExternalField.Pinning
import UniqueCFT.Lattice.ExternalField.PlaneLayer
import UniqueCFT.Lattice.ExternalField.PlaneStrip
import UniqueCFT.Lattice.ExternalField.ReportMass
import UniqueCFT.Lattice.ExternalField.ReportSet
import UniqueCFT.Lattice.ExternalField.Screening
import UniqueCFT.Lattice.ExternalField.Separated
import UniqueCFT.Lattice.ExternalField.Separator
import UniqueCFT.Lattice.ExternalField.SpatialMask
import UniqueCFT.Lattice.ExternalField.SurfaceEstimate
import UniqueCFT.Lattice.ExternalField.SurfaceMean
import UniqueCFT.Lattice.ExternalField.SurfaceNet
import UniqueCFT.Lattice.ExternalField.SurfaceOverlap
import UniqueCFT.Lattice.ExternalField.SurfacePower
import UniqueCFT.Lattice.ExternalField.Uniform
import UniqueCFT.Lattice.ExternalField.VisibleBand
import UniqueCFT.Lattice.ExternalField.VisibleScale
import UniqueCFT.Lattice.ExternalField.Window
import UniqueCFT.Lattice.ExternalField.Wire
import UniqueCFT.Analysis.Joint
import UniqueCFT.Analysis.ConcavePowerSum
import UniqueCFT.Analysis.OddsChain
import UniqueCFT.Analysis.OddsComposition
import UniqueCFT.Analysis.OddsCost
import UniqueCFT.Analysis.OddsCoupling
import UniqueCFT.Analysis.OddsGap
import UniqueCFT.Analysis.OddsLog
import UniqueCFT.Conformal.Deformation.StageBound
import UniqueCFT.Conformal.Deformation.StageBoundGrid
import UniqueCFT.Field.Coupling.DenseSystem
import UniqueCFT.Field.Coupling.DenseSpan
import UniqueCFT.Field.Coupling.Dense
import UniqueCFT.Field.Coupling.DenseUniv
import UniqueCFT.Entropy.Transfer.GermOverlap
import UniqueCFT.Lattice.Reserve.Event
import UniqueCFT.Lattice.Reserve.Family
import UniqueCFT.Lattice.Reserve.Germ
import UniqueCFT.Lattice.Reserve.Neighborhood
import UniqueCFT.Lattice.Reserve.Odds
import UniqueCFT.Lattice.Reserve.Overlap
import UniqueCFT.Lattice.Reserve.Proof
import UniqueCFT.Lattice.Reserve.Separated
import UniqueCFT.Lattice.Reserve.Spin
import UniqueCFT.Lattice.Reserve.Window
import UniqueCFT.Lattice.Reserve.WindowOdds
import UniqueCFT.Analysis.Fusion.Array
import UniqueCFT.Analysis.Fusion.Average
import UniqueCFT.Analysis.Fusion.Paired
import UniqueCFT.Lattice.Fusion.Boundary
import UniqueCFT.Lattice.Fusion.Control
import UniqueCFT.Lattice.Fusion.Detector
import UniqueCFT.Lattice.Fusion.Estimate
import UniqueCFT.Lattice.Fusion.Ghost
import UniqueCFT.Lattice.Fusion.GhostArray
import UniqueCFT.Lattice.Fusion.GhostAverage
import UniqueCFT.Lattice.Fusion.GhostBound
import UniqueCFT.Lattice.Fusion.GhostDeletion
import UniqueCFT.Lattice.Fusion.GhostField
import UniqueCFT.Lattice.Fusion.GhostGauge
import UniqueCFT.Lattice.Fusion.GhostLimit
import UniqueCFT.Lattice.Fusion.GhostMoment
import UniqueCFT.Lattice.Fusion.GhostResponse
import UniqueCFT.Lattice.Fusion.Laplace
import UniqueCFT.Lattice.Fusion.Leg.Bounds
import UniqueCFT.Lattice.Fusion.Leg.Box
import UniqueCFT.Lattice.Fusion.Leg.Cosh
import UniqueCFT.Lattice.Fusion.Leg.Density
import UniqueCFT.Lattice.Fusion.Leg.Dose
import UniqueCFT.Lattice.Fusion.Leg.EvenShell
import UniqueCFT.Lattice.Fusion.Leg.Far
import UniqueCFT.Lattice.Fusion.Leg.Gap
import UniqueCFT.Lattice.Fusion.Leg.Mass
import UniqueCFT.Lattice.Fusion.Leg.Mirror
import UniqueCFT.Lattice.Fusion.Leg.Placement
import UniqueCFT.Lattice.Fusion.Leg.Read
import UniqueCFT.Lattice.Fusion.Leg.Regular
import UniqueCFT.Lattice.Fusion.Leg.Remote
import UniqueCFT.Lattice.Fusion.Leg.Response
import UniqueCFT.Lattice.Fusion.Leg.Reverse
import UniqueCFT.Lattice.Fusion.Leg.Selection
import UniqueCFT.Lattice.Fusion.Leg.Shell
import UniqueCFT.Lattice.Fusion.Leg.Uniform
import UniqueCFT.Lattice.Fusion.Leg.Walk
import UniqueCFT.Lattice.Fusion.Linear
import UniqueCFT.Lattice.Fusion.OuterMirror
import UniqueCFT.Lattice.Fusion.OuterProduct
import UniqueCFT.Lattice.Fusion.Profile
import UniqueCFT.Lattice.Fusion.Proof
import UniqueCFT.Lattice.Fusion.Reading
import UniqueCFT.Lattice.Fusion.Sample
import UniqueCFT.Lattice.Fusion.Sector
import UniqueCFT.Lattice.Fusion.Separation
import UniqueCFT.Lattice.Fusion.Split
import UniqueCFT.Lattice.Fusion.Survival
import UniqueCFT.Lattice.Fusion.Target
import UniqueCFT.Lattice.Fusion.Terminal
import UniqueCFT.Lattice.Fusion.Tolerance
import UniqueCFT.Lattice.Signed.Amplify
import UniqueCFT.Lattice.Signed.Approximation
import UniqueCFT.Lattice.Signed.Barrier
import UniqueCFT.Lattice.Signed.Bounded
import UniqueCFT.Lattice.Signed.Centered
import UniqueCFT.Lattice.Signed.Combination
import UniqueCFT.Lattice.Signed.CombinationLimit
import UniqueCFT.Lattice.Signed.CombinationLinear
import UniqueCFT.Lattice.Signed.CombinationMinor
import UniqueCFT.Lattice.Signed.Composition
import UniqueCFT.Lattice.Signed.Cosh
import UniqueCFT.Lattice.Signed.Cost
import UniqueCFT.Lattice.Signed.Density
import UniqueCFT.Lattice.Signed.Determinant
import UniqueCFT.Lattice.Signed.Distance
import UniqueCFT.Lattice.Signed.Extreme
import UniqueCFT.Lattice.Signed.Factor
import UniqueCFT.Lattice.Signed.Factorization
import UniqueCFT.Lattice.Signed.LiftBound
import UniqueCFT.Lattice.Signed.LiftRadius
import UniqueCFT.Lattice.Signed.LiftSample
import UniqueCFT.Lattice.Signed.LiftTest
import UniqueCFT.Lattice.Signed.LiftTransfer
import UniqueCFT.Lattice.Signed.Local
import UniqueCFT.Lattice.Signed.Minor
import UniqueCFT.Lattice.Signed.Normalize
import UniqueCFT.Lattice.Signed.Parity
import UniqueCFT.Lattice.Signed.Pattern
import UniqueCFT.Lattice.Signed.Power
import UniqueCFT.Lattice.Signed.Prediction
import UniqueCFT.Lattice.Signed.Proof
import UniqueCFT.Lattice.Signed.Quotient
import UniqueCFT.Lattice.Signed.RankOne
import UniqueCFT.Lattice.Signed.Replacement
import UniqueCFT.Lattice.Signed.ScaleChoice
import UniqueCFT.Lattice.Signed.Sinh
import UniqueCFT.Lattice.Signed.SinhApproximation
import UniqueCFT.Lattice.Signed.SinhLimit
import UniqueCFT.Lattice.Signed.Small
import UniqueCFT.Lattice.Signed.Statement
import UniqueCFT.Lattice.Signed.Submultiplicative
import UniqueCFT.Lattice.Signed.Support
import UniqueCFT.Lattice.Signed.Table
import UniqueCFT.Lattice.Signed.Window
import UniqueCFT.Lattice.SignedPivot.Applied
import UniqueCFT.Lattice.SignedPivot.Approximation
import UniqueCFT.Lattice.SignedPivot.Band
import UniqueCFT.Lattice.SignedPivot.Cone
import UniqueCFT.Lattice.SignedPivot.Current
import UniqueCFT.Lattice.SignedPivot.Difference
import UniqueCFT.Lattice.SignedPivot.Exhaustion
import UniqueCFT.Lattice.SignedPivot.Expansion
import UniqueCFT.Lattice.SignedPivot.Factor
import UniqueCFT.Lattice.SignedPivot.Laplace
import UniqueCFT.Lattice.SignedPivot.Leg
import UniqueCFT.Lattice.SignedPivot.Middle
import UniqueCFT.Lattice.SignedPivot.Normalize
import UniqueCFT.Lattice.SignedPivot.Odd
import UniqueCFT.Lattice.SignedPivot.OrdinaryBox
import UniqueCFT.Lattice.SignedPivot.OrdinaryProfile
import UniqueCFT.Lattice.SignedPivot.OrdinarySector
import UniqueCFT.Lattice.SignedPivot.Potential
import UniqueCFT.Lattice.SignedPivot.Product
import UniqueCFT.Lattice.SignedPivot.Projection
import UniqueCFT.Lattice.SignedPivot.Pull
import UniqueCFT.Lattice.SignedPivot.Reading
import UniqueCFT.Lattice.SignedPivot.Row
import UniqueCFT.Lattice.SignedPivot.Support
import UniqueCFT.Lattice.SignedPivot.Total
import UniqueCFT.Lattice.SignedPivot.Walsh
import UniqueCFT.Lattice.SignedPivot.Weight
import UniqueCFT.Lattice.SignedPivot.Wire
import UniqueCFT.Lattice.SignedPivot.Witness
import UniqueCFT.Lattice.Reserve.Union
import UniqueCFT.Lattice.Strip.Window.Comparison.Finite
import UniqueCFT.Lattice.Strip.Window.Comparison.Observation
import UniqueCFT.Lattice.Strip.Window.Comparison.Pair
import UniqueCFT.Lattice.Strip.Window.Comparison.Product
import UniqueCFT.Lattice.Strip.Window.Comparison.Proof
import UniqueCFT.Lattice.Strip.Window.Comparison.Side
import UniqueCFT.Lattice.Strip.Window.Comparison.Trial
import UniqueCFT.Lattice.Strip.Window.Comparison.Uniform
import UniqueCFT.Lattice.Strip.Window.Comparison.Witness
import UniqueCFT.Geometry.Sector.Puncture
import UniqueCFT.Geometry.Sector.Strong
import UniqueCFT.Geometry.Sector.Separation
import UniqueCFT.Geometry.Sector.Opposite
import UniqueCFT.Geometry.Sector.Flatten
import UniqueCFT.Geometry.Sector.Shadow
import UniqueCFT.Geometry.Sector.Fill
import UniqueCFT.Geometry.Sector.Constant
import UniqueCFT.Geometry.Sector.Outside
import UniqueCFT.Conformal.Modular.Sector.Fill
import UniqueCFT.Conformal.Modular.Sector.Hair
import UniqueCFT.Conformal.Modular.Sector.Shift
import UniqueCFT.Geometry.Sector.Level.Pack
import UniqueCFT.Geometry.Sector.Level.Notch
import UniqueCFT.Geometry.Sector.Level.Fill
import UniqueCFT.Conformal.Sector.Outward
import UniqueCFT.Conformal.Modular.Table.Spike.Result
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Exact audit of the public theorem declarations from this layer. -/

open Lean in
set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let extras : Array Name := #[`UniqueCFT.Analysis.Joint,
    `UniqueCFT.Analysis.ConcavePowerSum,
    `UniqueCFT.Analysis.OddsChain,
    `UniqueCFT.Analysis.OddsComposition,
    `UniqueCFT.Analysis.OddsCost,
    `UniqueCFT.Analysis.OddsCoupling,
    `UniqueCFT.Analysis.OddsGap,
    `UniqueCFT.Analysis.OddsLog,
    `UniqueCFT.Conformal.Deformation.StageBound,
    `UniqueCFT.Conformal.Deformation.StageBoundGrid,
    `UniqueCFT.Field.Coupling.DenseSystem,
    `UniqueCFT.Field.Coupling.DenseSpan,
    `UniqueCFT.Field.Coupling.Dense,
    `UniqueCFT.Field.Coupling.DenseUniv,
    `UniqueCFT.Entropy.Transfer.GermOverlap,
    `UniqueCFT.Lattice.Reserve.Event,
    `UniqueCFT.Lattice.Reserve.Family,
    `UniqueCFT.Lattice.Reserve.Germ,
    `UniqueCFT.Lattice.Reserve.Neighborhood,
    `UniqueCFT.Lattice.Reserve.Odds,
    `UniqueCFT.Lattice.Reserve.Overlap,
    `UniqueCFT.Lattice.Reserve.Proof,
    `UniqueCFT.Lattice.Reserve.Separated,
    `UniqueCFT.Lattice.Reserve.Spin,
    `UniqueCFT.Lattice.Reserve.Window,
    `UniqueCFT.Lattice.Reserve.WindowOdds,
    `UniqueCFT.Analysis.Fusion.Array,
    `UniqueCFT.Analysis.Fusion.Average,
    `UniqueCFT.Analysis.Fusion.Paired,
    `UniqueCFT.Lattice.Fusion.Boundary,
    `UniqueCFT.Lattice.Fusion.Control,
    `UniqueCFT.Lattice.Fusion.Detector,
    `UniqueCFT.Lattice.Fusion.Estimate,
    `UniqueCFT.Lattice.Fusion.Ghost,
    `UniqueCFT.Lattice.Fusion.GhostArray,
    `UniqueCFT.Lattice.Fusion.GhostAverage,
    `UniqueCFT.Lattice.Fusion.GhostBound,
    `UniqueCFT.Lattice.Fusion.GhostDeletion,
    `UniqueCFT.Lattice.Fusion.GhostField,
    `UniqueCFT.Lattice.Fusion.GhostGauge,
    `UniqueCFT.Lattice.Fusion.GhostLimit,
    `UniqueCFT.Lattice.Fusion.GhostMoment,
    `UniqueCFT.Lattice.Fusion.GhostResponse,
    `UniqueCFT.Lattice.Fusion.Laplace,
    `UniqueCFT.Lattice.Fusion.Leg.Bounds,
    `UniqueCFT.Lattice.Fusion.Leg.Box,
    `UniqueCFT.Lattice.Fusion.Leg.Cosh,
    `UniqueCFT.Lattice.Fusion.Leg.Density,
    `UniqueCFT.Lattice.Fusion.Leg.Dose,
    `UniqueCFT.Lattice.Fusion.Leg.EvenShell,
    `UniqueCFT.Lattice.Fusion.Leg.Far,
    `UniqueCFT.Lattice.Fusion.Leg.Gap,
    `UniqueCFT.Lattice.Fusion.Leg.Mass,
    `UniqueCFT.Lattice.Fusion.Leg.Mirror,
    `UniqueCFT.Lattice.Fusion.Leg.Placement,
    `UniqueCFT.Lattice.Fusion.Leg.Read,
    `UniqueCFT.Lattice.Fusion.Leg.Regular,
    `UniqueCFT.Lattice.Fusion.Leg.Remote,
    `UniqueCFT.Lattice.Fusion.Leg.Response,
    `UniqueCFT.Lattice.Fusion.Leg.Reverse,
    `UniqueCFT.Lattice.Fusion.Leg.Selection,
    `UniqueCFT.Lattice.Fusion.Leg.Shell,
    `UniqueCFT.Lattice.Fusion.Leg.Uniform,
    `UniqueCFT.Lattice.Fusion.Leg.Walk,
    `UniqueCFT.Lattice.Fusion.Linear,
    `UniqueCFT.Lattice.Fusion.OuterMirror,
    `UniqueCFT.Lattice.Fusion.OuterProduct,
    `UniqueCFT.Lattice.Fusion.Profile,
    `UniqueCFT.Lattice.Fusion.Proof,
    `UniqueCFT.Lattice.Fusion.Reading,
    `UniqueCFT.Lattice.Fusion.Sample,
    `UniqueCFT.Lattice.Fusion.Sector,
    `UniqueCFT.Lattice.Fusion.Separation,
    `UniqueCFT.Lattice.Fusion.Split,
    `UniqueCFT.Lattice.Fusion.Survival,
    `UniqueCFT.Lattice.Fusion.Target,
    `UniqueCFT.Lattice.Fusion.Terminal,
    `UniqueCFT.Lattice.Fusion.Tolerance,
    `UniqueCFT.Lattice.Signed.Amplify,
    `UniqueCFT.Lattice.Signed.Approximation,
    `UniqueCFT.Lattice.Signed.Barrier,
    `UniqueCFT.Lattice.Signed.Bounded,
    `UniqueCFT.Lattice.Signed.Centered,
    `UniqueCFT.Lattice.Signed.Combination,
    `UniqueCFT.Lattice.Signed.CombinationLimit,
    `UniqueCFT.Lattice.Signed.CombinationLinear,
    `UniqueCFT.Lattice.Signed.CombinationMinor,
    `UniqueCFT.Lattice.Signed.Composition,
    `UniqueCFT.Lattice.Signed.Cosh,
    `UniqueCFT.Lattice.Signed.Cost,
    `UniqueCFT.Lattice.Signed.Density,
    `UniqueCFT.Lattice.Signed.Determinant,
    `UniqueCFT.Lattice.Signed.Distance,
    `UniqueCFT.Lattice.Signed.Extreme,
    `UniqueCFT.Lattice.Signed.Factor,
    `UniqueCFT.Lattice.Signed.Factorization,
    `UniqueCFT.Lattice.Signed.LiftBound,
    `UniqueCFT.Lattice.Signed.LiftRadius,
    `UniqueCFT.Lattice.Signed.LiftSample,
    `UniqueCFT.Lattice.Signed.LiftTest,
    `UniqueCFT.Lattice.Signed.LiftTransfer,
    `UniqueCFT.Lattice.Signed.Local,
    `UniqueCFT.Lattice.Signed.Minor,
    `UniqueCFT.Lattice.Signed.Normalize,
    `UniqueCFT.Lattice.Signed.Parity,
    `UniqueCFT.Lattice.Signed.Pattern,
    `UniqueCFT.Lattice.Signed.Power,
    `UniqueCFT.Lattice.Signed.Prediction,
    `UniqueCFT.Lattice.Signed.Proof,
    `UniqueCFT.Lattice.Signed.Quotient,
    `UniqueCFT.Lattice.Signed.RankOne,
    `UniqueCFT.Lattice.Signed.Replacement,
    `UniqueCFT.Lattice.Signed.ScaleChoice,
    `UniqueCFT.Lattice.Signed.Sinh,
    `UniqueCFT.Lattice.Signed.SinhApproximation,
    `UniqueCFT.Lattice.Signed.SinhLimit,
    `UniqueCFT.Lattice.Signed.Small,
    `UniqueCFT.Lattice.Signed.Statement,
    `UniqueCFT.Lattice.Signed.Submultiplicative,
    `UniqueCFT.Lattice.Signed.Support,
    `UniqueCFT.Lattice.Signed.Table,
    `UniqueCFT.Lattice.Signed.Window,
    `UniqueCFT.Lattice.SignedPivot.Applied,
    `UniqueCFT.Lattice.SignedPivot.Approximation,
    `UniqueCFT.Lattice.SignedPivot.Band,
    `UniqueCFT.Lattice.SignedPivot.Cone,
    `UniqueCFT.Lattice.SignedPivot.Current,
    `UniqueCFT.Lattice.SignedPivot.Difference,
    `UniqueCFT.Lattice.SignedPivot.Exhaustion,
    `UniqueCFT.Lattice.SignedPivot.Expansion,
    `UniqueCFT.Lattice.SignedPivot.Factor,
    `UniqueCFT.Lattice.SignedPivot.Laplace,
    `UniqueCFT.Lattice.SignedPivot.Leg,
    `UniqueCFT.Lattice.SignedPivot.Middle,
    `UniqueCFT.Lattice.SignedPivot.Normalize,
    `UniqueCFT.Lattice.SignedPivot.Odd,
    `UniqueCFT.Lattice.SignedPivot.OrdinaryBox,
    `UniqueCFT.Lattice.SignedPivot.OrdinaryProfile,
    `UniqueCFT.Lattice.SignedPivot.OrdinarySector,
    `UniqueCFT.Lattice.SignedPivot.Potential,
    `UniqueCFT.Lattice.SignedPivot.Product,
    `UniqueCFT.Lattice.SignedPivot.Projection,
    `UniqueCFT.Lattice.SignedPivot.Pull,
    `UniqueCFT.Lattice.SignedPivot.Reading,
    `UniqueCFT.Lattice.SignedPivot.Row,
    `UniqueCFT.Lattice.SignedPivot.Support,
    `UniqueCFT.Lattice.SignedPivot.Total,
    `UniqueCFT.Lattice.SignedPivot.Walsh,
    `UniqueCFT.Lattice.SignedPivot.Weight,
    `UniqueCFT.Lattice.SignedPivot.Wire,
    `UniqueCFT.Lattice.SignedPivot.Witness,
    `UniqueCFT.Lattice.Reserve.Union,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Finite,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Observation,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Pair,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Product,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Proof,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Side,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Trial,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Uniform,
    `UniqueCFT.Lattice.Strip.Window.Comparison.Witness,
    `UniqueCFT.Geometry.Sector.Puncture,
    `UniqueCFT.Geometry.Sector.Strong,
    `UniqueCFT.Geometry.Sector.Separation,
    `UniqueCFT.Geometry.Sector.Opposite,
    `UniqueCFT.Geometry.Sector.Flatten,
    `UniqueCFT.Geometry.Sector.Shadow,
    `UniqueCFT.Geometry.Sector.Fill,
    `UniqueCFT.Geometry.Sector.Constant,
    `UniqueCFT.Geometry.Sector.Outside,
    `UniqueCFT.Conformal.Modular.Sector.Fill,
    `UniqueCFT.Conformal.Modular.Sector.Hair,
    `UniqueCFT.Conformal.Modular.Sector.Shift,
    `UniqueCFT.Geometry.Sector.Level.Pack,
    `UniqueCFT.Geometry.Sector.Level.Notch,
    `UniqueCFT.Geometry.Sector.Level.Fill,
    `UniqueCFT.Conformal.Sector.Outward,
    `UniqueCFT.Conformal.Modular.Table.Spike.Result]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut mods : Nat := 0
  let mut checked : Nat := 0
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected challenge or reference import {mod}"
  for idx in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[idx]!
    unless (`UniqueCFT.Lattice.ExternalField).isPrefixOf mod || extras.contains mod do
      continue
    mods := mods + 1
    for ci in env.header.moduleData[idx]!.constants do
      unless ci.isTheorem && !isPrivateName ci.name && !ci.name.isInternal do
        continue
      let axs ← collectAxioms ci.name
      for ax in axs do
        unless allowed.contains ax do throwError "Unexpected axiom {ax} in {ci.name}"
      checked := checked + 1
  if mods != 242 || checked == 0 then
    throwError "Unexpected audit scope {mods} modules and {checked} theorems"
  IO.println s!"Checked {checked} public theorems in {mods} modules and scanned {env.allImportedModuleNames.size} imports."

