module

public import StressTensor.IsingIII.FieldIdentity.Reference
public import StressTensor.IsingIII.FieldIdentity.Polynomial
public import StressTensor.IsingIII.Generation.Readout.Fixed.Main
public import UniqueCFT.Conformal.Magnetic.Orbit
public import UniqueCFT.Field.Spectrum.Cluster

/-! # Nontrivial translation response in every nonempty open set -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

variable (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    {O : Set (Point 2)}

/-- The derivative of a magnetic word in the first spatial direction. -/
def response (R : WightmanFamily 2) (v : List RealTest) : GNS.space R :=
  deriv (fun t => (GNS.timeGroup R (Radial.axis 1)).U t (GNS.vector R v)) 0

theorem hasDerivAt_response (R : WightmanFamily 2) (v : List RealTest) :
    HasDerivAt (fun t => (GNS.timeGroup R (Radial.axis 1)).U t (GNS.vector R v)) (response R v) 0 :=
  ((GNS.vector_smooth R (Radial.axis 1) v).differentiable (by simp) 0).hasDerivAt

private theorem fixed_if_zero {v : List RealTest} (hz : response R v = 0) (t : ℝ) :
    GNS.translation R (t • Radial.axis 1) (GNS.vector R v) = GNS.vector R v := by
  have hd := hasDerivAt_response R v
  rw [hz] at hd
  exact UniqueCFT.Magnetic.orbit_curve (U := GNS.timeGroup R (Radial.axis 1))
    (f := fun _ => GNS.vector R v) (g := fun _ => 0)
    (fun _ => hasDerivAt_const _ _) (fun _ => hd) t

include D M in
/-- A vanishing response on one nonempty local word family would make
the spatial translations trivial by cyclicity. Clustering then violates
the centered, nonzero shear measurement. -/
theorem response_ne (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ v : List RealTest, LocalWord O v ∧ response R v ≠ 0 := by
  by_contra! hz
  have he (t : ℝ) (x : GNS.space R) :
      GNS.translation R (t • Radial.axis 1) x = x := by
    let A := GNS.translation R (t • Radial.axis 1)
    apply (polynomial_dense h.2.1.reconstruction ho hn).induction
      (P := fun y => A y = y) ?_ (isClosed_eq A.continuous continuous_id) x
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v,hv,rfl⟩ := hy
      exact fixed_if_zero (hz _ hv) _
    | zero => exact map_zero A
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  have ht : ∀ᶠ t : ℝ in atTop, (t • Radial.axis 1) 0 = 0 :=
    Eventually.of_forall fun _ => by simp [Radial.axis]
  have hs : Tendsto (fun t : ℝ => ∑ j : Fin 2, ((t • Radial.axis 1) j.succ)^2) atTop atTop := by
    simp [Radial.axis, Fin.sum_univ_two]
  have hc := GNS.Spectrum.cluster R (a := fun t : ℝ => t • Radial.axis 1)
    ht hs (bT D M 0 1) (bT D M 0 1)
  rw [Generation.Readout.Fixed.orthogonal, zero_mul] at hc
  simp_rw [he] at hc
  exact RadialSpin.Intrinsic.stress_shear_ne D M
    (inner_self_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc))

end StressTensor.IsingIII.FieldIdentity
