module

public import UniqueCFT.Conformal.Transfer.Disk
public import UniqueCFT.Lattice.Signed.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative heat comparison at a single disk scale

The constants precede the choice of the field law and the observation
time. Only the signed lattice determinant is used in addition to the
actual subsequential-limit hypotheses and the reconstruction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Metric Entropy.Planar Coupling
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum GNS.Spectrum.Wick StripWindow.Interior
open Diamond.Domain.Magnetic.Plane
open scoped InnerProductSpace

attribute [local instance] plane_le

/-- The bound is homogeneous in the operator. The same real coefficient
works for all positive heat times larger than the chosen outer radius. -/
theorem exists_heat_bound (ν : CriticalState) (hν : Mixing.SignedDeterminant ν) :
    ∃ b C ζ : ℝ, 2 ≤ b ∧ 0 < C ∧ 0 < ζ ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        {K : CorrelationKernel} {R : WightmanFamily 2}
        (P : Profile) (hμ : IsSubsequentialScalingLimit ν p a μ)
        (hK : RepresentsSeparatedMoments μ K) (hR : IsWightmanReconstruction μ R)
        (N : Records μ) {h : ℝ} (hh : 0 < h),
      ∀ B ∈ planeReading hμ hR N (ball 0 h),
      ⟪GNS.vacuum R,B (GNS.vacuum R)⟫_ℂ = 0 →
      (planeConjugation μ).act (identification hμ hR (B (GNS.vacuum R))) =
        identification hμ hR (B (GNS.vacuum R)) →
      ∀ {d t : ℝ}, h ≤ d → 7*d < 1 → 7*d < t → b*(6*h) < 7*d →
      ‖(timeHeat R).T t (B (GNS.vacuum R)) -
        realCoefficient P hμ hK hR h hh (B (GNS.vacuum R)) •
          (timeHeat R).T t (windowVector P hμ hK hR h hh)‖ ≤
        C * (6*h/(7*d))^ζ * (radial K (7*d) / radial K (6*h)) *
          ‖B‖ * ‖windowTest P hμ h hh‖ * ‖pivotTest P hμ‖ / radial K 4 := by
  obtain ⟨b,C,ζ,hb,hc,hζ,H⟩ := Signed.exists_local_determinant ν hν
  obtain ⟨L,hL,H'⟩ := exists_gns_representative ν
  have hL' := zero_lt_one.trans_le hL
  refine ⟨b,4*C*L,ζ,hb,by positivity,hζ,?_⟩
  intro p a μ K R P hμ hK hR N h hh B hB h₀ hfix d t hd hd' ht hsep
  obtain ⟨w, hw, hw'⟩ := H' hμ hR N 0 hh B hB
  have hnear : ∀ x ∈ proxyBall 0 h, dist x (planeLift 0) ≤ 6*h :=
    fun _ hx => (mem_ball.mp hx).le
  have hfar : ∀ x ∈ farAbove 0 d, 7*d ≤ dist x (planeLift 0) := fun _ hx => hx.2
  have he := H hμ hK (planeLift 0) (by positivity : 0 < 6*h) hsep _ _ hnear hfar
  have hd₀ := hh.trans_le hd
  have h₁ := TwoPoint.radial_pos hμ hK (by positivity : 0 < 7*d)
  have h₂ := TwoPoint.radial_pos hμ hK (by positivity : 0 < 6*h)
  have h₃ := TwoPoint.radial_pos hμ hK (by norm_num : 0 < (4 : ℝ))
  have hD : 0 ≤ C * (6*h/(7*d))^ζ * (radial K (7*d) / radial K (6*h)) := by positivity
  refine (disk_heat P hμ hK hR hh hd ht hd' he hD hw h₀ hfix).trans ?_
  refine div_le_div_of_nonneg_right ?_ h₃.le
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hw' (mul_nonneg (by norm_num) hD)).trans_eq (by ring)

end UniqueCFT.Transfer
end
