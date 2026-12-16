module

public import UniqueCFT.Model.Report.Null.FarLevels
public import UniqueCFT.Lattice.Report.Arc.Far.MeanError

/-! Separation and spectral truncation of the actual lattice
pairing. The spectral cutoff may be chosen after the target order,
while the power of the macroscopic size is independent of that order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial (level)
open Arc (Mark Local MeanContinuous)
open Arc.Far
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    {B : Base A} {w : Radial.Weight} {a : Y} {q : A ⊗[ℝ] Radial.Space Y}
    {ι τ : Type*} {C : ℝ} {U : ℕ} (g : ι → Sample τ C U)
    {J : ι → Local A Y} {ℓ : Local A Y →ₗ[A] A}
    (L : ∀ e, Local A Y →ₗ[A] Mark A ↥(level hcf.1 e))
    (M : ∀ e, Mark A ↥(level hcf.1 e) →ₗ[A] Local A Y)

theorem far_expansion
    (hlm : ∀ e v, L e (M e v) = v)
    (ho : ∀ e f, e ≠ f → (L e).comp (M f) = 0)
    (hfo : ∀ m p : ℕ, ∃ D : ℕ, ∀ V : Local A Y, (∀ e ∈ Set.Icc (0:ℝ) D, L e V = 0) →
      FiniteOrder m p (fun k => Resampling.project B w a q k V))
    (hJ : Framed ((Sample.scale τ C U).pull g) (fun i => (g i).u) (fun i => (g i).width) J)
    (hℓ : MeanContinuous ℓ) (hz : ∀ X ∈ Resampling.extended B w a q, ℓ X = 0)
    (hq : Resampling.RegularEnergy w a q) (l : A →ₗ[ℝ] ℝ) (r : ℝ) :
    ∃ Q : ℕ, ∀ N : ℕ, ∃ D : ℕ, ∀ V : Local A Y, (∀ e < r, L e V = 0) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i, (g i).R ^ N *
        |l (ℓ (Arc.prod A Y (J i) (shiftA A Y (g i).u V))) -
          ∑ e ∈ retainedLevels hμ hcf r D,
            l (ℓ (Arc.prod A Y (J i) (shiftA A Y (g i).u (M e (L e V)))))| ≤
              K * (g i).H ^ Q := by
  obtain ⟨p,Q,hh⟩ := Sample.mean_error g hJ hℓ hz hq l
  refine ⟨Q,fun N => ?_⟩
  obtain ⟨D,hd⟩ := hfo N p
  refine ⟨D,fun V hv => ?_⟩
  obtain ⟨K,hK,hb⟩ := hh N _ (hd _ (remove_levels hμ hcf L M hlm ho V hv D))
  refine ⟨K,hK,fun i => ?_⟩
  simpa only [map_sub,map_sum] using hb i

end UniqueCFT.Report.Null
end

