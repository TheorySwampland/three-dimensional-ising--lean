module

public import StressTensor.Unit.Slot

/-! The two representatives span the symmetric traceless response under
coordinate exchange. In particular the common template suffices on a
nonsymmetric test, without choosing new couplings or normalizations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Radial (Ambient)
open StressTensor.Conservation (stf stf_symm stf_trace)
open StressTensor.Measurement (shear symmetricProbe)
open StressTensor.KernelScale (AtPolarization)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {P : Native.Response hμ hs} {V : Point 2 → ℝ → Ambient μ}
    {L : ℝ → ℝ × ℝ} {A : Tensor} {z : ℝ → NormalizationFactor}

theorem Reads.probe (hf : Reads P V L Native.face) : Reads P V L (symmetricProbe 1) := by
  have h : Reads P V L ((1/2 : ℝ) • (Native.face + Native.face.transpose)) :=
    Reads.smul (Reads.add hf hf.transpose) _
  rw [Native.face, Matrix.transpose_single] at h
  exact @h

theorem Reads.traceless_matrix (hd : Reads P V L Native.axial) (hf : Reads P V L Native.face)
    (hsym : A.IsSymm) (ht : A.trace = 0) : Reads P V L A := by
  have h : Reads P V L shear := hd
  have h02 : Reads P V L (permute (Cube.exchange 1 2) shear) := h.exchange 1 2
  have h21 : Reads P V L (permute (Cube.exchange 0 2) shear) := h.exchange 0 2
  have hf02 : Reads P V L (permute (Cube.exchange 1 2) (symmetricProbe 1)) :=
    Reads.exchange hf.probe 1 2
  have hf21 : Reads P V L (permute (Cube.exchange 0 2) (symmetricProbe 1)) :=
    Reads.exchange hf.probe 0 2
  rw [permute_diagonal] at h02 h21
  rw [permute_face] at hf02 hf21
  change Reads P V L (diagonalTest 0 2) at h02
  change Reads P V L (diagonalTest 2 1) at h21
  change Reads P V L (faceTest 0 2) at hf02
  change Reads P V L (faceTest 2 1) at hf21
  have h12 : Reads P V L (diagonalTest 1 2) := by
    have hneg : Reads P V L ((-1 : ℝ) • diagonalTest 2 1) := h21.smul (-1)
    simp only [diagonalTest, neg_one_smul, neg_sub] at hneg
    exact @hneg
  have hf12 : Reads P V L (faceTest 1 2) := by
    rw [faceTest, add_comm]
    exact hf21
  rw [polarization_decomposition A hsym ht]
  intro b r x o ho ρ hρ
  exact Reads.add (Reads.add (Reads.add (Reads.add (h02.smul (A 0 0)) (h12.smul (A 1 1)))
    (Reads.smul hf.probe (2 * A 0 1))) (hf02.smul (2 * A 0 2))) (hf12.smul (2 * A 1 2))
    r x o ho ρ hρ

/-- A traceless exterior response needs no postprocessing. -/
theorem stress_of_representatives (hP : P.W 1 = 0)
    (hd : AtPolarization ν p μ L Native.axial (fun x ρ => (P.data V).stress x ρ Native.axial))
    (hf : AtPolarization ν p μ L Native.face (fun x ρ => (P.data V).stress x ρ Native.face)) :
    Joint.StressAt ν p μ L (P.data V).stress := by
  intro b r x o ho ρ hρ A
  have hu : Reads P V L (stf A) :=
    Reads.traceless_matrix hd hf (stf_symm A) (stf_trace A)
  exact hu.of_stf hP r x o ho ρ hρ

/-- With an arbitrary affine response the scalar part is removed. This
does not change either representative, or the magnetic observations. -/
theorem stress_traceless (P : Native.Response hμ hs) (V : Point 2 → ℝ → Ambient μ)
    (hd : AtPolarization ν p μ L Native.axial (fun x ρ => (P.data V).stress x ρ Native.axial))
    (hf : AtPolarization ν p μ L Native.face (fun x ρ => (P.data V).stress x ρ Native.face)) :
    Joint.StressAt ν p μ L (P.traceless.data V).stress := by
  have ha : Reads P.traceless V L Native.axial :=
    Reads.equivalent hd P.W_traceless_axial.symm (fun _ _ _ => rfl)
  have hb : Reads P.traceless V L Native.face :=
    Reads.equivalent hf P.W_traceless_face.symm (fun _ _ _ => rfl)
  intro b r x o ho ρ hρ A
  exact stress_of_representatives P.W_traceless_one ha hb r x o ho ρ hρ A

theorem strong_traceless (P : Native.Response hμ hs) (hv : Joint.MagneticFamily ν p μ z V)
    (hd : AtPolarization ν p μ L Native.axial (fun x ρ => (P.data V).stress x ρ Native.axial))
    (hf : AtPolarization ν p μ L Native.face (fun x ρ => (P.data V).stress x ρ Native.face)) :
    Joint.Strong ν p μ z L (P.traceless.data V) :=
  Joint.strong_of_stress (stress_traceless P V hd hf) hv

end StressTensor.Unit
end
