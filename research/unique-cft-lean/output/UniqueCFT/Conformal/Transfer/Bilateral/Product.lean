module

public import UniqueCFT.Conformal.Transfer.Bilateral.Probe

/-! Products of opposite-side readings lie in the record outside the
central ball. Their spin samples converge strongly on the same coupling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Filter Entropy Entropy.Transfer Coupling
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick
open UniqueCFT.Transfer (Samples reflectSpin farAbove)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U : Set (Point 2)} {z : ℂ} {h : ℝ}

theorem mirror_distance (x : Point 2) (z : ℂ) :
    dist (timeMirror.motion x) (planeLift z) ≤ dist x (planeLift z) := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  rw [timeMirror_apply]
  by_cases hi : i = 0
  · subst i
    simpa [QFTInfra.OsterwalderSchraderAxiom.timeReflection,planeLift,Real.dist_eq] using
      dist_le_pi_dist x (planeLift z) 0
  · simpa [QFTInfra.OsterwalderSchraderAxiom.timeReflection,hi] using
      dist_le_pi_dist x (planeLift z) i

def remote (z : ℂ) (h : ℝ) := {x : Point 2 | 7*h ≤ dist x (planeLift z)}

theorem mirror_remote : timeMirror.motion ⁻¹' farAbove z h ⊆ remote z h :=
  fun _ hx => hx.2.trans (mirror_distance _ _)

namespace Probe

variable (F G : Probe U)

def product (μ : FieldLaw) := boundedSample μ.toMeasure measurable_id (F.read * G.reflected)

theorem product_ae (μ : FieldLaw) :
    F.product G μ =ᵐ[μ.toMeasure] fun ω => F.read ω * G.read (timeMirror.sample ω) :=
  boundedSample_ae measurable_id (F.read * G.reflected)

theorem product_samples (r : UniqueCFT.Transfer.Realization ν p a μ) :
    Samples r (fun n σ => F.row (ν := ν) (p := p) (a := a) n σ *
      G.row (ν := ν) (p := p) (a := a) n (reflectSpin σ)) (F.product G μ) := by
  have he (n : ℕ) (σ : SpinConfiguration) :
      F.row (ν := ν) (p := p) (a := a) n σ *
      G.row (ν := ν) (p := p) (a := a) n (reflectSpin σ) =
      (F.read * G.reflected) (normalizedMagnetization ν p (a n) σ) := by
    rw [row,row,reflect_field ν p (r.limit.1.1 n)]
    rfl
  simp_rw [he]
  exact samples r _ (F.product_ae G μ)

theorem product_mem (F G : Probe (farAbove z h)) (μ : FieldLaw) :
    F.product G μ ∈ lpMeas ℝ ℝ (localField (remote z h)) 2 μ.toMeasure := by
  have hf := F.measurable.mono
    (localField_mono (show farAbove z h ⊆ remote z h from fun _ hx => hx.2)) le_rfl
  have hg := (G.measurable.comp (timeMirror.sample_local _)).mono
    (localField_mono mirror_remote) le_rfl
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((hf.mul hg).stronglyMeasurable.aestronglyMeasurable.congr (F.product_ae G μ).symm)

theorem product_pair (hp : MeasurePreserving timeMirror.sample μ.toMeasure μ.toMeasure)
    (w : Lp ℝ 2 μ.toMeasure) :
    ⟪w,F.product G μ⟫ =
      ∫ ω, F.value μ ω * w ω * G.value μ (timeMirror.sample ω) ∂μ.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [F.product_ae G μ,F.value_ae μ,hp.quasiMeasurePreserving.ae_eq_comp
    (G.value_ae μ)] with ω h₁ h₂ h₃
  change G.value μ (timeMirror.sample ω) = _ at h₃
  rw [Real.inner_apply,h₁,h₂,h₃]
  exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

end Probe
end UniqueCFT.StripWindow.Interior.Bilateral
end
