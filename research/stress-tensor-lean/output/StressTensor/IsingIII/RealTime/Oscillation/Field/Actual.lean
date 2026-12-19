module

public import StressTensor.IsingIII.RealTime.Oscillation.Field.Spatial
public import StressTensor.IsingIII.RealTime.Oscillation.Field.Derivative
public import StressTensor.IsingIII.RealTime.Chain.Matrix

/-! Both point matrices transform under the *original* magnetic translation
group. The proof uses the same plane identification, the same variance law
and the actual translation of each species of shell representative. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Coupling
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ)
open scoped InnerProductSpace SchwartzMap

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
open _root_.StressTensor.IsingIII.RealTime.Oscillation (join_add segment_space undo_space undo_adjoint_space)
open UniqueCFT.Diamond.Domain (energy)

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (i j : Fin 3)

theorem bare_space (A : Tensor) (v y : Place) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ξ : GNS.space R) :
    GNS.translation R (join 0 v) (D.bare M y A hs ht ξ) =
      D.bare M (y+v) A hs ht (GNS.translation R (join 0 v) ξ) := by
  have he := D.translate (join 0 v) (join 0 y) (min s t) A
  rw [join_add] at he
  exact segment_space M (tangent h p ha) v (D.capped _ _ (lt_min hs ht))
    (D.capped _ _ (lt_min hs ht)) he (-s) t ξ

theorem gap_space (v y : Place) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ξ : GNS.space R) :
    GNS.translation R (join 0 v) (D.gap M y i j hs ht ξ) =
      D.gap M (y+v) i j hs ht (GNS.translation R (join 0 v) ξ) := by
  rw [gap, gap, smul_apply, smul_apply, map_smul, D.bare_space]

theorem block_space (v y : Place) (m n : ℕ) (ξ : GNS.space R) :
    GNS.translation R (join 0 v) (D.block M y i j m n ξ) =
      D.block M (y+v) i j m n (GNS.translation R (join 0 v) ξ) := by
  simp only [block, ContinuousLinearMap.comp_apply, undo_adjoint_space, D.gap_space, undo_space]

theorem spatial : (D.matrix M i j).Spatial := D.block_space M i j

theorem stress_translation (f : 𝓢(Point 2, ℂ)) (v : Point 2) {ξ : GNS.space R}
    (hx : Smooth R ξ) :
    GNS.translation R v (D.stress M i j f ξ) =
      D.stress M i j (f.compSubConstCLM ℂ v) (GNS.translation R v ξ) :=
  (D.matrix M i j).field_translation (D.spatial M i j) f v hx

theorem stress_direction (v : Point 2) (f : 𝓢(Point 2, ℂ)) {ξ : GNS.space R}
    (hx : Smooth R ξ) :
    energy (GNS.timeGroup R v) (D.stress M i j f ξ) =
      Complex.I⁻¹ • D.stress M i j (LineDeriv.lineDerivOp (-v) f) ξ +
        D.stress M i j f (energy (GNS.timeGroup R v) ξ) :=
  (D.matrix M i j).field_direction (D.spatial M i j) v f hx

end Source

namespace Chain

variable (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : Unit.Model μ R p)

theorem magnetic_space (v y : Place) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ξ : GNS.space R) :
    GNS.translation R (join 0 v) (magnetic h ha M y hs ht ξ) =
      magnetic h ha M (y+v) hs ht (GNS.translation R (join 0 v) ξ) := by
  have he := magnetic_translate h p ha (join 0 v) (join 0 y) (lt_min hs ht)
  rw [join_add] at he
  exact segment_space M (tangent h p ha) v (magnetic_cap h p _ (lt_min hs ht))
    (magnetic_cap h p _ (lt_min hs ht)) he (-s) t ξ

theorem magneticBlock_space (v y : Place) (m n : ℕ) (ξ : GNS.space R) :
    GNS.translation R (join 0 v) (magneticBlock h ha M y m n ξ) =
      magneticBlock h ha M (y+v) m n (GNS.translation R (join 0 v) ξ) := by
  simp only [magneticBlock, ContinuousLinearMap.comp_apply, undo_adjoint_space,
    magnetic_space, undo_space]

theorem magneticMatrix_spatial : (magneticMatrix h ha M).Spatial := magneticBlock_space h ha M

theorem magneticField_translation (f : 𝓢(Point 2, ℂ)) (v : Point 2) {ξ : GNS.space R}
    (hx : Smooth R ξ) :
    GNS.translation R v (magneticField h ha M f ξ) =
      magneticField h ha M (f.compSubConstCLM ℂ v) (GNS.translation R v ξ) :=
  (magneticMatrix h ha M).field_translation (magneticMatrix_spatial h ha M) f v hx

theorem magneticField_direction (v : Point 2) (f : 𝓢(Point 2, ℂ)) {ξ : GNS.space R}
    (hx : Smooth R ξ) :
    energy (GNS.timeGroup R v) (magneticField h ha M f ξ) =
      Complex.I⁻¹ • magneticField h ha M (LineDeriv.lineDerivOp (-v) f) ξ +
        magneticField h ha M f (energy (GNS.timeGroup R v) ξ) :=
  (magneticMatrix h ha M).field_direction (magneticMatrix_spatial h ha M) v f hx

end Chain
end StressTensor.IsingIII.RealTime
end
