module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Window.Local
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Window.Exact
public import StressTensor.IsingIII.FieldIdentity.Dilation.Main

/-! The candidate on the joint domain supplies the undamped vectors.
We use only its physical scaling law to shrink a test. The radial graph
on every smaller scale is a consequence of the original local graph. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace ComplexConjugate
open MeasureTheory
open QFTInfra.WightmanAxiom (JointField)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (RealAffiliatedOn)
open QuarterTurn (toSphere)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

variable {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}
    (s : FieldIdentity.Candidate J S) {O : Set (Point 2)} {N : VonNeumannAlgebra (GNS.space R)}
    (hN : Geometry.Wedge.conjugate (DoubleCone.Vh h) N ≤ Modular.Bisognano.right R)
    (hl : ∀ i j, RealAffiliatedOn J (S i j) O N)
    {f : RealTest} (hf : Edge.Supported O f)

/-- A physical vacuum column in the transport domain, constructed
directly from affiliation on the indicated real-time region. -/
def jointWindow (i j : Fin 3) : (toSphere h p ha).domain :=
  ⟨(J.act (S i j) (JointField.complexify f) J.vacuum).val,
    (joint_domain h p ha hN s.regular s.vacuum (s.self i j) (hl i j) hf).choose⟩

theorem jointWindow_val (i j : Fin 3) :
    (jointWindow h p ha s hN hl hf i j).val =
      (J.act (S i j) (JointField.complexify f) J.vacuum).val := rfl

variable (hs : ∀ i j, ∀ r : ℝ, 0 < r →
      J.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r 3 (S i j))

include hs

theorem jointWindow_graph (i j : Fin 3) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ((J.act (S i j) (JointField.complexify (Diamond.scaleTest 0 (Real.log r) f)) J.vacuum).val,
      cubic (Probe.scale h p) (toSphere h p ha (jointWindow h p ha s hN hl hf i j)) r) ∈
        (toSphere h p ha).graph := by
  rw [s.scaled_apply h i j f (hs i j) hr]
  exact contract_graph h p ha (jointWindow h p ha s hN hl hf i j) hr hr'

theorem jointWindow_unit (hm : (∫ x, f x) = 1) (i j : Fin 3) :
    Tendsto (fun r => (timeHeat R).T 1 (contract h (jointWindow h p ha s hN hl hf i j).val r))
      (𝓝[>] 0) (𝓝 (s.points i j)) :=
  s.scaled_limit h i j (hs i j) hf.1 hm

/-- Arbitrary real mass and arbitrary positive damping. -/
theorem jointWindow_damped (i j : Fin 3) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r => (timeHeat R).T t (contract h (jointWindow h p ha s hN hl hf i j).val r))
      (𝓝[>] 0) (𝓝 ((((∫ x, f x) : ℝ) : ℂ) •
        (FieldIdentity.VacuumMap.ofJoint J s.regular (S i j)).damped t)) := by
  let V := FieldIdentity.VacuumMap.ofJoint J s.regular (S i j)
  have ht' := V.damped_limit (s.component_spectral i j) (s.component_covariant i j) ht hf.1
  refine ht'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact congrArg ((timeHeat R).T t) (s.scaled_apply h i j f (hs i j) hr)

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
