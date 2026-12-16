import UniqueCFT.Entropy.Planar.Matrix.Definition
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
open Filter TopologicalSpace
open scoped CStarAlgebra Topology
namespace UniqueCFT.Entropy.Planar
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
#synth PosPart (Op H)
#synth ContinuousFunctionalCalculus ℝ (Op H) IsSelfAdjoint
#synth IsometricContinuousFunctionalCalculus ℝ (Op H) IsSelfAdjoint
#synth StarOrderedRing (Op H)
#synth NonnegSpectrumClass ℝ (Op H)
#check IsStarProjection.isSelfAdjoint
#check IsStarProjection.isIdempotentElem
#check IsSelfAdjoint.star_eq
#check isSelfAdjoint_one
#check norm_one_le
#check norm_one_le_one
#check realPart
#check imaginaryPart
#check realPart_add_I_smul_imaginaryPart
#check realPart_apply
#check imaginaryPart_apply
#check IsStarProjection.zero
#check isStarProjection_zero
#check isStarProjection_one
