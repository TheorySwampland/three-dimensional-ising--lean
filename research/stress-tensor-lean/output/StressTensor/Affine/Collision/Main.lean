module

public import StressTensor.Affine.Collision.Bound
public import StressTensor.Affine.Norm.Spread.Main
public import StressTensor.Affine.Posterior.Coefficient
public import StressTensor.Affine.Posterior.Regime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform fourth-moment estimate for the complete differentiated
magnetic experiment. The admissible patch radius is independent of the
velocity bound and of all observation masks. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision Overlap MeasureTheory Filter

universe u

/-- The full integer lattice, unit central differences, arbitrary
exterior mask and arbitrary normalized bounded exterior reweighting.
The coefficient estimate applies to every ordered tensor degree. -/
theorem weighted_bound (ν : CriticalState) (dmax : ℝ) (hd : 0 < dmax) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l : ℝ, 0 < l → l ≤ δ → WeightedBound.{u} ν dmax l := by
  obtain ⟨u⟩ := exists_tool ν
  let A := 4096 * (u.b : ℝ)
  let L := 64 * A * (A * (A + 1))
  have plan : Plan u.b A L := ⟨u.large, le_rfl, le_rfl⟩
  let W := (A + 1) ^ 2
  have hW : 1 ≤ W := by unfold W; nlinarith [plan.large]
  obtain ⟨α, γ, J, hα, hαγ, hγ, hJ, hslide, hscale⟩ := sliding_and_dose ν
  have hg : 0 < γ := by linarith
  obtain ⟨q⟩ := calibration_of_sliding hg plan.one_le hJ
    (ν := ν) (fun d R hd hR => (hslide d R hd hR).1)
  obtain ⟨Q, hQ, hdata⟩ := Spread.exists_data ν hd
  obtain ⟨c, K, δ₀, hc, hK, hδ₀, hδ₁, hfamily⟩ := window_family.{u} ν hd hg hscale hQ hW
  let C := max 1 (max (labelConstant K c) (Q ^ 3 * u.costConstant q))
  have hC : 1 ≤ C := le_max_left _ _
  have hL : labelConstant K c ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hM : Q ^ 3 * u.costConstant q ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨δ₁, hp, htarget⟩ := Posterior.small_regime hγ hC
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hp, ?_⟩
  intro l hl hsmall H hH
  have hl₀ := hsmall.trans (min_le_left _ _)
  have hl₁ := hsmall.trans (min_le_right _ _)
  let g : Geometry := ⟨⟨γ, l, hγ, hl, hl₀.trans hδ₁⟩, A, by linarith [plan.large]⟩
  obtain ⟨B, hB, hfinal⟩ := htarget g.s rfl hl₁ (4 * H) (by positivity)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hfamily g rfl rfl hl₀, eventually_scale hl,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with s hwin hls hs
  intro D b hb o T v j hv hlip hsupp Y _ ρ _ U hu w hw
  obtain ⟨m⟩ := hdata D b s o l hl hls hb
  refine Posterior.coefficient_of_tilt (hw.posterior_measurable hu.measurable)
    hw.posterior_nonneg hw.total hB.le ?_
  intro η hη ht n
  have hwindows := hwin D b hb o T m ρ U hu w hw η ht
  exact (moment_integral (g := g) u q plan m hs hH hv hlip hsupp j hu.measurable hw η
    hc hK hQ hC hL hM hwindows n).trans (hfinal n)

end StressTensor.Affine.Collision
end
