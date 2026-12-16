module

public import UniqueCFT.Conformal.Spectrum.Projection
import UniqueCFT.Lattice.Transfer.Markov

/-! Concrete transfer at every subsequential Ising limit. The plane
separation used to identify the OS Hilbert space and to compress time
translations is the lattice Markov theorem, for this same field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Entropy.Planar Coupling
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {E : Euclidean 2} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

include hμ in
theorem separates : Separates μ := UniqueCFT.Transfer.germ_separation hμ

def actualPlane (h : Pair E R) (hE : IsSchwingerFamilyOf μ E) : Plane μ :=
  ofSeparation hμ h hE (separates hμ)

def partner : Euclidean 2 := hR.2.choose

theorem partner_spec : IsSchwingerFamilyOf μ (partner hR) := hR.2.choose_spec.1

theorem actualPair : Pair (partner hR) R := by
  obtain ⟨_,_,_,_,hg⟩ := partner_spec hR
  exact ⟨hg,hR.2.choose_spec.2.1⟩

def identification : space R ≃ₗᵢ[ℂ] Space globalGerm μ.toMeasure :=
  (actualPlane hμ (actualPair hR) (partner_spec hR)).identification hμ
    (actualPair hR) (partner_spec hR)

theorem identification_vacuum :
    identification hμ hR (GNS.vacuum R) = Entropy.Planar.vacuum globalGerm μ.toMeasure :=
  (actualPlane hμ (actualPair hR) (partner_spec hR)).identification_vacuum hμ
    (actualPair hR) (partner_spec hR)

theorem identification_word {n : ℕ} (u : OrderedTest n) :
    identification hμ hR ((actualPair hR).word u) = record hμ ⟨n,u⟩ :=
  (actualPlane hμ (actualPair hR) (partner_spec hR)).identification_word hμ
    (actualPair hR) (partner_spec hR) u

def receiving (t : ℝ) (x : space R) : Lp ℂ 2 μ.toMeasure :=
  sampleShift hμ t (identification hμ hR x).val

theorem receiving_norm (t : ℝ) (x : space R) : ‖receiving hμ hR t x‖ = ‖x‖ := by
  rw [receiving, LinearIsometry.norm_map]
  exact (identification hμ hR).norm_map _

theorem project {t : ℝ} (ht : 0 ≤ t) (x : space R) :
    identification hμ hR ((timeHeat R).T t x) =
      (plane μ).orthogonalProjectionOnto (receiving hμ hR t x) :=
  (actualPlane hμ (actualPair hR) (partner_spec hR)).project hμ
    (actualPair hR) (partner_spec hR) ht x

theorem transfer :
    Diamond.Domain.Magnetic.Plane.Transfer (timeHeat R) (identification hμ hR)
      (receiving hμ hR) :=
  ⟨fun _ ht => project hμ hR ht.1.le, fun t _ x => (receiving_norm hμ hR t x).le⟩

end UniqueCFT.GNS.Spectrum.Wick
end
