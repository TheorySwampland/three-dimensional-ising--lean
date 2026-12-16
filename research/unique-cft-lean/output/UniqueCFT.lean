module

public import UniqueCFT.Analysis.Rigidity.Curve.Existence
public import UniqueCFT.Analysis.Rigidity.Gradient.Descent
public import UniqueCFT.Analysis.Rigidity.Velocity.AnchorBend
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCompress
public import UniqueCFT.Analysis.Rigidity.Velocity.Fixed
public import UniqueCFT.Analysis.Rigidity.Velocity.LogGradient
public import UniqueCFT.Analysis.Rigidity.Velocity.ScaleField
public import UniqueCFT.Analysis.Scaling.Assemble
public import UniqueCFT.Analysis.Scaling.Instrument
public import UniqueCFT.Geometry.Collar
public import UniqueCFT.Geometry.Sector.Level.Value
public import UniqueCFT.Field.Coupling.Magnetic
public import UniqueCFT.Field.MomentDeterminationCriterion
public import UniqueCFT.Limit.DilationUnit
public import UniqueCFT.Limit.OrbitRatio
public import UniqueCFT.Lattice.Even.Moment
public import UniqueCFT.Lattice.Inner.Rectangle.Finite
public import UniqueCFT.Lattice.Mirror.Mixing
public import UniqueCFT.Lattice.PlaneConvergence
public import UniqueCFT.Lattice.PlanePure
public import UniqueCFT.Lattice.Signed.Proof
public import UniqueCFT.Lattice.Strip.Bounds
public import UniqueCFT.Lattice.Strip.Window.Rate
public import UniqueCFT.Lattice.SweepIsing
public import UniqueCFT.Lattice.TubeIsing
public import UniqueCFT.Conformal.Diamond.Conformal
public import UniqueCFT.Conformal.Domain.FutureIdentity
public import UniqueCFT.Conformal.Magnetic.ConeScale
public import UniqueCFT.Conformal.Modular.Bisognano.Ground
public import UniqueCFT.Conformal.Modular.Sector.Four
public import UniqueCFT.Conformal.Modular.Tomita
public import UniqueCFT.Conformal.ObservationBoundPath
public import UniqueCFT.Conformal.ObservationBoundReduction
public import UniqueCFT.Conformal.Sector.Outward
public import UniqueCFT.Conformal.Spectrum.CompletedKinematics
public import UniqueCFT.Conformal.Strict.Result
public import UniqueCFT.Conformal.Transfer.HeatBound
public import UniqueCFT.Conformal.WardObservation
public import UniqueCFT.Model.AnalyticLimit
public import UniqueCFT.Model.AngularEndpoint
public import UniqueCFT.Model.AngularPlane
public import UniqueCFT.Model.AngularTable
public import UniqueCFT.Model.CompletedPlane
public import UniqueCFT.Model.Conclusion
public import UniqueCFT.Model.Cost
public import UniqueCFT.Model.Cut
public import UniqueCFT.Model.DualOrbit
public import UniqueCFT.Model.Equality
public import UniqueCFT.Model.Fractional
public import UniqueCFT.Model.HereditaryLimit
public import UniqueCFT.Model.Line
public import UniqueCFT.Model.Loop
public import UniqueCFT.Model.Loop.Repair.Warp
public import UniqueCFT.Model.Magnetic
public import UniqueCFT.Model.Net
public import UniqueCFT.Model.Observation
public import UniqueCFT.Model.OrbitReading
public import UniqueCFT.Model.Physical
public import UniqueCFT.Model.Plane
public import UniqueCFT.Model.PlaneRigidity
public import UniqueCFT.Model.Reading
public import UniqueCFT.Model.Report.Hereditary
public import UniqueCFT.Model.Report.Null.MarkScalar
public import UniqueCFT.Model.Report.Null.RealMode
public import UniqueCFT.Model.Report.Spatial.ArcExpectation
public import UniqueCFT.Model.Report.Spatial.Spectral
public import UniqueCFT.Model.Report.Split
public import UniqueCFT.Model.ScalarObstruction
public import UniqueCFT.Model.SpinExponent
public import UniqueCFT.Model.StageRows
public import UniqueCFT.Model.UniqueLimit
public import UniqueCFT.Model.WindowTrial

/-!
# The three-dimensional critical Ising field

The model layer combines the lattice, limit, selection and covariance
arguments. Each branch has its own imports. Comparator declarations live
in separate modules so the library can also serve other problems.
-/
