module

public import StressTensor.IsingIII.EvenPair.Radial.Basic
public import StressTensor.IsingIII.EvenCurrent.Lowest.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An additional positive level below the magnetic energy would form a
nonzero minor with the magnetic vector. The signed determinant estimate
rules this out without a parity assumption on the hypothetical level. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open Filter MeasureTheory UniqueCFT.Radial UniqueCFT.Signed
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open RadialSpin.Odd (magnet magnet_facts magnet_ne_zero)
open Real (exp exp_pos)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {K : CorrelationKernel} {hs : IsScaleCovariant μ Δ}

private theorem mode_cov {x : Space μ} (hx : Mode hs d x) (hd : 0 < d)
    (u : Space μ) {t : ℝ} (ht : 0 ≤ t) :
    cov μ.toMeasure (move hs t x.val) u.val = exp (-t * d) * ⟪x,u⟫ := by
  rw [cov, mean_move, hx.mean_zero hd, zero_mul, sub_zero, integral_product, ← S_inner,
    hx t ht, sphere_smul_left]

private theorem squeeze {ζ B M : ℝ} (hd : d < Δ) (hζ : 0 < ζ)
    (h : ∀ᶠ t : ℝ in atTop,
      exp (-t * d) * exp (-t * Δ) * |M| ≤ exp (-t * (2 * Δ + ζ)) * B) : M = 0 := by
  have hp : 0 < Δ - d + ζ := by linarith only [hd, hζ]
  have ht : Tendsto (fun t : ℝ => exp (-((Δ - d + ζ) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hp)
  have hz := ht.mul_const B
  rw [zero_mul] at hz
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto hz
  filter_upwards [h] with t hh
  apply le_of_mul_le_mul_left _ (mul_pos (exp_pos (-t*d)) (exp_pos (-t*Δ)))
  refine hh.trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring

theorem no_level_below (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (hK : RepresentsSeparatedMoments μ K)
    {x m : Space μ} (hm : Mode hcf.1 Δ m) (hne : m ≠ 0)
    (hd : 0 < d) (hd' : d < Δ) (hx : Mode hcf.1 d x) : x = 0 := by
  have hΔ := hd.trans hd'
  have ho : ⟪x,m⟫ = 0 := by
    rw [← component_self _ hx, component_inner, component_other hμ hcf hm hd'.ne,
      inner_zero_right]
  obtain ⟨C, ζ, _, hζ, hbound⟩ := EvenCurrent.Lowest.radial_minor (ν := ν) hμ hcf.1 hK
  let M (w : Space μ) := size μ.toMeasure w.val
  have hz : ‖x‖ ^ 2 * ‖m‖ ^ 2 = 0 := by
    apply squeeze (B := C * M x * M m * M x * M m) hd' hζ
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t hdet ht
    have hh := hdet x m x m
    rw [Minor, mode_cov hx hd x ht, mode_cov hm hΔ m ht, mode_cov hx hd m ht,
      ho, mul_zero, zero_mul, sub_zero, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      size_move, size_move] at hh
    rw [← abs_of_pos (mul_pos (exp_pos (-t*d)) (exp_pos (-t*Δ))), ← abs_mul]
    refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
    · congr 1
      ring
    · unfold M
      ring
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))))

variable {z : ℝ → NormalizationFactor} {η : FieldLaw} {R : WightmanFamily 2}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

include ha

theorem mode_below_magnetic (hd : 0 < d) (hd' : d < Δ)
    {x : Space (Probe.law η p)} (hx : Mode (Probe.scale h p) d x) : x = 0 := by
  obtain ⟨K,hK,_⟩ := (Probe.conformal h p).2
  exact no_level_below (ν := ν) ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) hK (magnet_facts h p ha).2.2.1 (magnet_ne_zero h p ha) hd hd' hx

theorem component_below_magnetic (hd : 0 < d) (hd' : d < Δ) (x : Space (Probe.law η p)) :
    component (Probe.scale h p) d x = 0 :=
  mode_below_magnetic h p ha hd hd' (component_mode
    ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.conformal h p) d x)

theorem component_magnetic (x : Space (Probe.law η p)) :
    component (Probe.scale h p) Δ x =
      (⟪x, magnet h p⟫ / ‖magnet h p‖ ^ 2) • magnet h p := by
  have hm := (magnet_facts h p ha).2.2.1
  have hw := component_mode ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) Δ x
  have he := EvenCurrent.magnetic_lowest h p ha hw
  rw [component_inner, component_self _ hm] at he
  exact he

end StressTensor.IsingIII.EvenPair.Radial
end
