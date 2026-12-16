module

public import UniqueCFT.Conformal.Transfer.Standard
public import UniqueCFT.Conformal.Transfer.RealityPlane
public import UniqueCFT.Conformal.Domain.PlanarNet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Centered disk insertions in the Wightman Hilbert space

The coefficient is real on vectors fixed by plane conjugation. This
condition is imposed on the vector obtained by acting on the vacuum.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Metric Entropy.Kosaki Entropy.Planar Coupling
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum GNS.Spectrum.Wick StripWindow.Interior
open Diamond.Domain.Magnetic.Plane
open scoped InnerProductSpace

attribute [local instance] plane_le

theorem exists_gns_representative (ν : CriticalState) :
    ∃ L : ℝ, 1 ≤ L ∧
    ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {R : WightmanFamily 2}
      (hμ : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)
      (D : Records μ) (z : ℂ) {h : ℝ}, 0 < h →
    ∀ B ∈ planeReading hμ hR D (ball z h), ∃ w : Lp ℂ 2 μ.toMeasure,
      Represents μ z h (identification hμ hR (B (GNS.vacuum R))).val w ∧ ‖w‖ ≤ L * ‖B‖ := by
  obtain ⟨L,hL,H⟩ := exists_plane_representative ν
  refine ⟨L,hL,?_⟩
  intro p a μ R hμ hR D z h hh B hB
  let J := identification hμ hR
  have hnet : J.conjStarAlgEquiv B ∈ D.net (ball z h) := hB
  obtain ⟨w,hw,hb⟩ := H hμ D z hh _ hnet
  have hnorm : ‖J.conjStarAlgEquiv B‖ ≤ ‖B‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, J.norm_map]
    simpa only [J.symm.norm_map] using B.le_opNorm (J.symm v)
  rw [← identification_vacuum hμ hR, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show J.symm (identification hμ hR (GNS.vacuum R)) = GNS.vacuum R from
      J.symm_apply_apply _] at hw
  exact ⟨w,hw,hb.trans (mul_le_mul_of_nonneg_left hnorm (zero_le_one.trans hL))⟩

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (P : Profile) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : IsWightmanReconstruction μ R)
    {h d t C D : ℝ} {B : GNS.space R} {w : Lp ℂ 2 μ.toMeasure}

theorem disk_heat (hh : 0 < h) (hd : h ≤ d) (ht : 7*d < t) (hd' : 7*d < 1)
    (he : Signed.Estimate μ.toMeasure (localField (proxyBall 0 h))
      (localField (farAbove 0 d)) C D)
    (hD : 0 ≤ D) (hw : Represents μ 0 h (identification hμ hR B).val w)
    (hB : ⟪GNS.vacuum R,B⟫_ℂ = 0)
    (hfixed : (planeConjugation μ).act (identification hμ hR B) = identification hμ hR B) :
    ‖(timeHeat R).T t B -
      realCoefficient P hμ hK hR h hh B • (timeHeat R).T t (windowVector P hμ hK hR h hh)‖ ≤
      4 * D * ‖w‖ * ‖windowTest P hμ h hh‖ * ‖pivotTest P hμ‖ / radial K 4 := by
  have hl := pivot_lower P hμ hK hh (by linarith)
  have hp := TwoPoint.radial_pos hμ hK (by norm_num : 0 < (4 : ℝ))
  have h' := heat_ratio hμ hR hh hd ht he hD hw hB (identification_window P hμ hK hR hh)
    (windowTest_mem P hμ hK hh) (pivotTest_mem P hμ hK (hh.trans_le hd) hd')
    (P.limit_zero hμ hK _) (hp.trans_le hl)
  rw [coefficient_eq_real P hμ hK hR hh B (complexVector_of_fixed hfixed), Complex.coe_smul] at h'
  exact h'.trans (div_le_div_of_nonneg_left (by positivity) hp hl)

end UniqueCFT.Transfer
end
