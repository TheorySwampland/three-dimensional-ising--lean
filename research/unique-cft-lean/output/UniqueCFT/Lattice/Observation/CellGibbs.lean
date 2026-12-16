module

public import UniqueCFT.Observation.CellLaw
public import UniqueCFT.Lattice.Mixing.Covariance
public import UniqueCFT.Lattice.Observation.Gibbs

/-! Finite Ising measures and the spatial mixing input. The same normalized
real weights appear in the Gaussian likelihood and in the distribution of
the underlying spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ)

/-- The spin marginal used for a coupled finite observation. -/
def gibbsLaw : Measure (V → Bool) := finiteLaw (Gibbs.prior J g)

instance gibbsLaw_probability : IsProbabilityMeasure (gibbsLaw J g) :=
  finiteLaw_probability (fun σ => (Gibbs.prior_pos J g σ).le) (Gibbs.prior_sum J g)

theorem gibbsLaw_singleton (σ : V → Bool) :
    gibbsLaw J g {σ} = ENNReal.ofReal (Gibbs.prior J g σ) := by
  simp [gibbsLaw, finiteLaw, smul_apply, Pi.single_apply]

theorem ae_gibbsLaw_iff {P : (V → Bool) → Prop} :
    (∀ᵐ σ ∂gibbsLaw J g, P σ) ↔ ∀ σ, P σ := by
  rw [ae_iff_of_countable]
  exact ⟨fun h σ => h σ (by rw [gibbsLaw_singleton]
                            exact (ENNReal.ofReal_pos.mpr (Gibbs.prior_pos J g σ)).ne'),
    fun h σ _ => h σ⟩

theorem integral_gibbsLaw (F : (V → Bool) → ℝ) :
    (∫ σ, F σ ∂gibbsLaw J g) = DSS.average J g F := by
  rw [gibbsLaw, integral_finiteLaw (fun σ => (Gibbs.prior_pos J g σ).le), DSS.average,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _

theorem covariance_gibbsLaw (F H : (V → Bool) → ℝ) :
    covariance F H (gibbsLaw J g) =
      DSS.average J g (fun σ => F σ * H σ) - DSS.average J g F * DSS.average J g H := by
  have h (f : (V → Bool) → ℝ) : MemLp f 2 (gibbsLaw J g) :=
    (memLp_two_iff_integrable_sq Integrable.of_finite.aestronglyMeasurable).mpr
      Integrable.of_finite
  rw [covariance_eq_sub (h F) (h H), integral_gibbsLaw, integral_gibbsLaw, integral_gibbsLaw]
  rfl

variable {J g} {D C : ℝ} {S T : Finset V} {F H : (V → Bool) → ℝ}

theorem mixingBound_gibbsLaw_iff :
    MixingBound (gibbsLaw J g) F H D ↔
      |DSS.average J g (fun σ => F σ * H σ) - DSS.average J g F * DSS.average J g H| ≤
        D * DSS.average J g (fun σ => |F σ|) * DSS.average J g (fun σ => |H σ|) := by
  rw [MixingBound, covariance_gibbsLaw, integral_gibbsLaw, integral_gibbsLaw]

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
    {U Z : (V → Bool) × W → ℝ}

omit [Fintype V] [IsProbabilityMeasure ν] in
/-- Local dependence on the spin coordinates survives integration over
arbitrary auxiliary noise. -/
theorem spinLocal_noiseMean
    (h : ∀ σ τ : V → Bool, (∀ v ∈ S, σ v = τ v) → ∀ᵐ w ∂ν, U (σ, w) = U (τ, w)) :
    SpinLocal S (noiseMean ν U) :=
  fun σ τ hs => integral_congr_ae (h σ τ hs)

/-- A simultaneous spin and noise symmetry descends to a pointwise
spin symmetry. In particular a reflection-odd estimate survives averaging
over the independent white noises. -/
theorem noiseMean_gibbs_symmetry (τ : (V → Bool) → (V → Bool)) (R : W ≃ᵐ W)
    (hR : MeasurePreserving R ν ν) {a : ℝ}
    (h : ∀ᵐ x ∂(gibbsLaw J g).prod ν, U (τ x.1, R x.2) = a * U x) (σ : V → Bool) :
    noiseMean ν U (τ σ) = a * noiseMean ν U σ := by
  have hs := (ae_gibbsLaw_iff J g).mp (Measure.ae_ae_of_ae_prod h) σ
  unfold noiseMean
  rw [← hR.integral_comp' (fun w => U (τ σ, w)), ← integral_const_mul]
  exact integral_congr_ae hs

/-- Lift a finite two-block odds comparison all the way to a mixing bound
on noisy tests. The full spin functions may also depend on noise shared
with other cells of the same grid. -/
theorem MixingBound.of_gibbs_crossRatio
    (hU : MemLp U 2 ((gibbsLaw J g).prod ν)) (hZ : MemLp Z 2 ((gibbsLaw J g).prod ν))
    (hi : ∀ σ, IndepFun (fun w => U (σ, w)) (fun w => Z (σ, w)) ν)
    (h : CrossRatioBound (blockWeight J g S T) C) (hc : 1 ≤ C)
    (hS : SpinLocal S (noiseMean ν U)) (hT : SpinLocal T (noiseMean ν Z)) :
    MixingBound ((gibbsLaw J g).prod ν) U Z (C - 1) :=
  MixingBound.of_indep_noise (sub_nonneg.mpr hc) hU hZ (.of_forall hi)
    (mixingBound_gibbsLaw_iff.mpr (covariance_of_crossRatio h hc hS hT))

end UniqueCFT.Observation
end
