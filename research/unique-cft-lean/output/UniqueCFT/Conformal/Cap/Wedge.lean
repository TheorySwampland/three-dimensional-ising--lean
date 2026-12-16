module

public import UniqueCFT.Conformal.Cap.WedgeCore
public import UniqueCFT.Conformal.Cap.WedgeRegular
public import UniqueCFT.Conformal.Cap.WedgePair
public import UniqueCFT.Geometry.Cone.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Angular mean of a translated wedge on an actual heated probe.
The additive completed net is used both for the test diamond and
for every wedge. Pairing antipodal directions cancels the two base
readings exactly, before integration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Cap

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Geometry.Cone GNS.Spectrum Diamond.Future Diamond.Domain Filter MeasureTheory Set
open scoped Topology InnerProductSpace Real

theorem antipodal_mean {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2*π)) (he : ∀ θ, f θ + f (θ+π) = c) :
    Integrable f turn ∧ mean f = c/2 := by
  have hi : Integrable f turn := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : Integrable (fun θ => f (θ+π)) turn :=
    (hf.comp (continuous_id.add_const π)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hs : (∫ θ, f (θ+π) ∂turn) = ∫ θ, f θ ∂turn := by
    simpa only [sub_neg_eq_add] using integral_shift hp (-π)
  have hh := integral_add hi hj
  simp only [he,turn_integral_const,hs] at hh
  refine ⟨hi,(div_eq_iff turn_pos.ne').mpr ?_⟩
  linarith only [hh]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {ρ τ : ℝ} (hρ : 0 < ρ)
    (hτ : τ ∈ Ioc (0:ℝ) 1) {A : GNS.space R →L[ℂ] GNS.space R}
    (hA : A ∈ completed hμ hR (-ρ) (2*ρ))

include hρ hτ hA

theorem wedge_continuous (s b : ℝ) :
    Continuous (wedgeValue hμ hR ((timeHeat R).T τ (A (GNS.vacuum R))) s b) := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  obtain ⟨_,_,hh,hk,hl,hu⟩ := wedge_bounds hμ hR hρ hτ hA s b θ
  have hr := wedge_regular hμ hR hρ hτ hA s b θ
  exact hr.tendsto hh hk (wedge_compression hμ hR s b θ hr.standardAt) hl hu

/-- The coefficient is the same half-energy for every pair of
thresholds. Neither the probe nor the modular reading is normalized. -/
theorem wedge_mean (s b : ℝ) :
    let ξ := (timeHeat R).T τ (A (GNS.vacuum R))
    Integrable (wedgeValue hμ hR ξ s b) turn ∧
      mean (wedgeValue hμ hR ξ s b) =
        (⟪ξ,energy (GNS.timeGroup R Diamond.time) ξ⟫_ℂ).re/2 * (s-b) := by
  have hp : Function.Periodic
      (wedgeValue hμ hR ((timeHeat R).T τ (A (GNS.vacuum R))) s b) (2*π) := by
    intro θ
    unfold wedgeValue face
    rw [wedge_periodic s b θ]
  have he := wedge_pair hμ hR (b := b) (wedge_regular hμ hR hρ hτ hA s)
    (timeHeat_mem R Diamond.time hτ.1 _)
  obtain ⟨hi,hm⟩ := antipodal_mean (wedge_continuous hμ hR hρ hτ hA s b) hp he
  exact ⟨hi,hm.trans (by ring)⟩

end UniqueCFT.Cap
end
