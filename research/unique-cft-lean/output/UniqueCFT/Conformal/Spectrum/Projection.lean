module

public import UniqueCFT.Conformal.Spectrum.Compress
public import UniqueCFT.Conformal.Spectrum.Germ
public import UniqueCFT.Conformal.Domain.PlaneTransfer

/-! The positive-time transfer on the plane realization of the
Wightman field. The receiving vector is an actual measure-preserving
pullback on the Euclidean sample space before projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Entropy.Planar Coupling
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {E : Euclidean 2} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Plane μ)
    (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)

def Plane.identification : space R ≃ₗᵢ[ℂ] Space globalGerm μ.toMeasure :=
  (D.unitary hμ h hE).symm

theorem Plane.identification_word {n : ℕ} (u : OrderedTest n) :
    D.identification hμ h hE (h.word u) = record hμ ⟨n,u⟩ :=
  (D.unitary hμ h hE).symm_apply_eq.mpr (D.unitary_record hμ h hE ⟨n,u⟩).symm

theorem Plane.identification_vacuum :
    D.identification hμ h hE (GNS.vacuum R) = Entropy.Planar.vacuum globalGerm μ.toMeasure :=
  (D.unitary hμ h hE).symm_apply_eq.mpr (D.unitary_vacuum hμ h hE).symm

def Plane.receiving (t : ℝ) (x : space R) : Lp ℂ 2 μ.toMeasure :=
  sampleShift hμ t (D.identification hμ h hE x).val

theorem Plane.receiving_norm (t : ℝ) (x : space R) : ‖D.receiving hμ h hE t x‖ = ‖x‖ := by
  rw [receiving, LinearIsometry.norm_map]
  exact (D.identification hμ h hE).norm_map x

theorem Plane.project_word {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (u : OrderedTest n) :
    D.identification hμ h hE ((timeHeat R).T t (h.word u)) =
      (plane μ).orthogonalProjectionOnto (D.receiving hμ h hE t (h.word u)) := by
  rw [← h.word_heat ht, D.identification_word, receiving, D.identification_word]
  change (plane μ).orthogonalProjectionOnto ((shiftWord ht u).vector hμ) = _
  rw [← sampleShift_vector hμ ht]
  exact (D.compress hμ ht (u.vector_mem hμ)).symm

theorem Plane.project {t : ℝ} (ht : 0 ≤ t) (x : space R) :
    D.identification hμ h hE ((timeHeat R).T t x) =
      (plane μ).orthogonalProjectionOnto (D.receiving hμ h hE t x) := by
  let J := D.identification hμ h hE
  let L := J.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (continuation (positiveSpectrum R Diamond.time time_future) (Diamond.Domain.vertical t))
  let K := (plane μ).orthogonalProjectionOnto.comp
    ((sampleShift hμ t).toContinuousLinearMap.comp
      ((plane μ).subtypeL.comp J.toContinuousLinearEquiv.toContinuousLinearMap))
  change L x = K x
  refine h.total_words.induction (isClosed_eq L.continuous K.continuous)
    (fun u => D.project_word hμ h hE ht u.2) ?_ ?_ ?_ x
  · rw [map_zero, map_zero]
  · intro u v hu hv
    rw [map_add, map_add, hu, hv]
  · intro c y hy
    rw [map_smul, map_smul, hy]

theorem Plane.transfer :
    Diamond.Domain.Magnetic.Plane.Transfer (timeHeat R) (D.identification hμ h hE)
      (D.receiving hμ h hE) :=
  ⟨fun _ ht => D.project hμ h hE ht.1.le, fun t _ x => (D.receiving_norm hμ h hE t x).le⟩

end UniqueCFT.GNS.Spectrum.Wick
end
