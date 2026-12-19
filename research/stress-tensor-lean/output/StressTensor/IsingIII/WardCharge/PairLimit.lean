module

public import StressTensor.IsingIII.WardCharge.Basic
import StressTensor.IsingIII.WardCharge.Swap
import StressTensor.IsingIII.WardCharge.UniformIntegral

/-! Insert a fusing magnetic pair into a dilation charge. The position
and polarization of the integrated stress vary together on the compact
image of the strain window. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open DilationCharge
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {Δ c : ℝ} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}
    {A : Fin k → Tensor} {χ : RealTest} {p q e f : Point 2}

/-- Apply the compact pair law to the window and put the integrated
stress back in the first slot by permutation of the lattice limit. -/
theorem uniform_window (hU : UniformFusion Δ K c) (hl : HasSeparatedLimit ν z ℓ K)
    (hc : HasCompactSupport (strainWindow χ p)) (ht : Continuous (strainWindow χ p))
    (hs : ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (he : radius e = 1) (hf : radius f = 1) :
    TendstoUniformlyOn (fun r u =>
      (r ^ (2 * Δ) * integrand K x (ends y q e r) A χ p u -
        r ^ (2 * Δ) * integrand K x (ends y q f r) A χ p u) / r ^ 3)
      (fun u => c * integrand K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) χ p u)
      (𝓝[>] (0 : ℝ)) (tsupport (strainWindow χ p)) := by
  let W : Point 2 → Config 2 (k + 1) × Config 2 m × (Fin (k + 1) → Tensor) :=
    fun u => (Fin.cons u x, y, Fin.cons (strainWindow χ p u) A)
  have hW : Continuous W :=
    (continuous_id.finCons (A := fun _ : Fin (k + 1) => Point 2) (continuous_const (y := x))).prodMk
      (continuous_const.prodMk
        (ht.finCons (A := fun _ : Fin (k + 1) => Tensor) (continuous_const (y := A))))
  have hsep : ∀ w ∈ W '' tsupport (strainWindow χ p), IsSeparated (Fin.cons q w.1) w.2.1 := by
    rintro _ ⟨u, hu, rfl⟩
    exact separated_swap (hs u hu)
  have h := hU q _ (hc.isCompact.image hW) hsep e f he hf
  refine ((h.comp W).mono (Set.subset_preimage_image W _)).congr_right ?_
  intro u hu
  exact congrArg (c * ·) (kernel_swap hl (hs u hu) (strainWindow χ p u)
    (Primary.shear e f) A).symm

private theorem off_window (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) {u : Point 2} (hu : u ∉ tsupport (strainWindow χ p)) :
    integrand K x y A χ p u = 0 :=
  (K (k + 1) m (Fin.cons u x) y).map_coord_zero 0 (by
    rw [Fin.cons_zero]
    exact image_eq_zero_of_notMem_tsupport hu)

/-- The cubic difference limit survives integration against a fixed
dilation window separated from the pair center and the spectators. -/
theorem tendsto_chargePair (hU : UniformFusion Δ K c) (hl : HasSeparatedLimit ν z ℓ K)
    (hc : HasCompactSupport (strainWindow χ p)) (ht : Continuous (strainWindow χ p))
    (hs : ∀ u ∈ tsupport (strainWindow χ p), IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (he : radius e = 1) (hf : radius f = 1)
    (hi : ∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (integrand K x (ends y q e r) A χ p) volume)
    (hj : ∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (integrand K x (ends y q f r) A χ p) volume)
    (hL : Integrable (integrand K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) χ p) volume) :
    Tendsto (fun r : ℝ =>
      (chargePair Δ K x y A χ p q e r - chargePair Δ K x y A χ p q f r) / r ^ 3)
      (𝓝[>] 0) (𝓝 (c * charge K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) χ p)) := by
  have hw := uniform_window (A := A) hU hl hc ht hs he hf
  have hlim := tendsto_integral_of_uniform hc.isCompact.measurableSet
    hc.isCompact.measure_lt_top hw
    ((hi.and hj).mono fun r hr =>
      ((hr.1.const_mul _).sub (hr.2.const_mul _)).div_const (r ^ 3))
    (hL.const_mul c) (fun u hu => by simp only [off_window _ _ _ _ hu, mul_zero,
      sub_zero, zero_div, implies_true, and_self])
  rw [integral_const_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hi, hj] with r hi' hj'
  rw [integral_div, integral_sub (hi'.const_mul _) (hj'.const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

end StressTensor.IsingIII.WardCharge
end
