module

public import StressTensor.IsingIII.Generation.Product.Basic
public import StressTensor.IsingIII.Generation.Product.Convergence
import Mathlib.Tactic.Ring

/-! Truncation of a single multiplication recovers its graph exactly.
Commuting operators therefore transport both legs of a magnetic pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Product

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {u v : Plane.trials} {x y w : GNS.space R}

theorem cut_limit
    (h : Plane.Product (Plane.Profile.standard.limit hμ u)
      (M.identification hμ x) (M.identification hμ y)) :
    Tendsto (fun n => PlanePair.cut M hμ u n x) atTop (𝓝 y) := by
  let U := M.identification hμ
  have ht := h.truncate_limit (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u))
  have ht' : Tendsto (fun n => U (PlanePair.cut M hμ u n x)) atTop (𝓝 (U y)) :=
    ht.congr fun n => (PlanePair.cut_apply M hμ u n x).symm
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
    (U.symm.continuous.tendsto (U y)).comp ht'

theorem product_of_cut_limit
    (h : Tendsto (fun n => PlanePair.cut M hμ u n x) atTop (𝓝 y)) :
    Plane.Product (Plane.Profile.standard.limit hμ u)
      (M.identification hμ x) (M.identification hμ y) := by
  have hU := (M.identification hμ).continuous
  have ht : Tendsto (fun n => (M.identification hμ (PlanePair.cut M hμ u n x)).val)
      atTop (𝓝 (M.identification hμ y).val) :=
    (continuous_subtypeVal.tendsto _).comp ((hU.tendsto y).comp h)
  have he (n : ℕ) :
      (M.identification hμ (PlanePair.cut M hμ u n x)).val =ᵐ[(Probe.law μ p).toMeasure]
      fun ω => Plane.truncate n (Plane.Profile.standard.limit hμ u ω) •
        (M.identification hμ x).val ω := by
    rw [PlanePair.cut_apply]
    exact (Plane.record (lpMeas.aestronglyMeasurable ((Wick.traceProfile hμ).onTrials u)) n).op_smul _
  refine limit_ae ht ?_
  filter_upwards [ae_all_iff.mpr he] with ω hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Plane.truncate_eventually (Plane.Profile.standard.limit hμ u ω)] with n hn
  exact ((hω n).trans (congrArg (· • (M.identification hμ x).val ω) hn)).symm

theorem map_product {C : GNS.space R →L[ℂ] GNS.space R}
    (hc : ∀ n, Commute C (PlanePair.cut M hμ u n))
    (h : Plane.Product (Plane.Profile.standard.limit hμ u)
      (M.identification hμ x) (M.identification hμ y)) :
    Plane.Product (Plane.Profile.standard.limit hμ u)
      (M.identification hμ (C x)) (M.identification hμ (C y)) := by
  apply product_of_cut_limit M hμ
  refine ((C.continuous.tendsto y).comp (cut_limit M hμ h)).congr fun n => ?_
  exact DFunLike.congr_fun (hc n).eq x

theorem rel_of_pair
    (hv : Plane.Product (Plane.Profile.standard.limit hμ v)
      (M.identification hμ x) (M.identification hμ y))
    (hu : Plane.Product (Plane.Profile.standard.limit hμ u)
      (M.identification hμ y) (M.identification hμ w)) :
    Rel M hμ u v x w := by
  filter_upwards [hv, hu] with ω h₁ h₂
  change (M.identification hμ y).val ω =
    Plane.Profile.standard.limit hμ v ω • (M.identification hμ x).val ω at h₁
  change (M.identification hμ w).val ω =
    Plane.Profile.standard.limit hμ u ω • (M.identification hμ y).val ω at h₂
  change (M.identification hμ w).val ω = multiplier hμ u v ω • (M.identification hμ x).val ω
  rw [h₂, h₁, smul_smul, multiplier]

theorem symmetric {z : GNS.space R} (h : Rel M hμ u v x y) (h' : Rel M hμ u v w z) :
    ⟪y,w⟫_ℂ = ⟪x,z⟫_ℂ := by
  rw [← (M.identification hμ).inner_map_map y w, ← (M.identification hμ).inner_map_map x z]
  change ⟪(M.identification hμ y).val, (M.identification hμ w).val⟫_ℂ =
    ⟪(M.identification hμ x).val, (M.identification hμ z).val⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h, h'] with ω h₁ h₂
  rw [h₁, h₂]
  simp only [Complex.real_smul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end StressTensor.IsingIII.Generation.Product
end
