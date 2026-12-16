module

public import UniqueCFT.Conformal.Magnetic.HeatIntegral

/-!
# Spatial smearing of the heated point

Test against heated compact spatial readings. The difference is
orthogonal to every such reading and hence to each translated point
vector. It is then orthogonal to itself. No cyclicity assumption on
the one-insertion sector is necessary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum ClosedSubmodule
open scoped Topology InnerProductSpace

private theorem smearing_of_pairings {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : trials → E} {V : Place → E} (u : trials)
    (hi : Integrable (fun y => u.val y • V y))
    (hp : ∀ v, ⟪A v,A u⟫_ℝ = ∫ y, u.val y * ⟪A v,V y⟫_ℝ)
    (hc : ∀ y, ∃ f : ℕ → trials, Tendsto (fun n => A (f n)) atTop (𝓝 (V y))) :
    A u = ∫ y, u.val y • V y := by
  let d := A u - ∫ y, u.val y • V y
  have hd (v) : ⟪d,A v⟫_ℝ = 0 := by
    rw [real_inner_comm]
    unfold d
    rw [inner_sub_right, ← integral_inner hi]
    simp only [real_inner_smul_right, hp, sub_self]
  have he (y) : ⟪d,V y⟫_ℝ = 0 := by
    obtain ⟨f,hf⟩ := hc y
    exact tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℝ) hf)
      (tendsto_const_nhds.congr fun n => (hd (f n)).symm)
  apply sub_eq_zero.mp
  change d = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc
    ⟪d,d⟫_ℝ = ⟪d,A u⟫_ℝ - ∫ y, ⟪d,u.val y • V y⟫_ℝ := by
      rw [integral_inner hi, ← inner_sub_right]
    _ = 0 := by simp only [hd, real_inner_smul_right, he, mul_zero, integral_zero, sub_zero]

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) {r : ℝ}

theorem integrable_spatial_orbit (R : WightmanFamily 2) (u : trials) (x : GNS.space R) :
    Integrable (fun y => u.val y • GNS.translation R (join 0 y) x) := by
  have hc := (GNS.continuous_translation R x).comp (smooth_join 0).continuous
  exact (u.property.1.continuous.smul hc).integrable_of_hasCompactSupport u.property.2.smul_right

theorem smearing (hr : 0 < r) (u : trials) :
    (timeHeat R).T r (magneticVector P hμ hK hR u) =
      ∫ y : Place, u.val y • GNS.translation R (join 0 y) (heatPoint P hμ hK hR r) := by
  refine smearing_of_pairings
    (A := fun v => (timeHeat R).T r (magneticVector P hμ hK hR v))
    (V := fun y => GNS.translation R (join 0 y) (heatPoint P hμ hK hR r)) u
    (integrable_spatial_orbit R u _) ?_
    (fun y => ⟨fun n => moveTrial y (pointTrial n), moved_limit P hμ hK hR hr y⟩)
  intro v
  rw [magnetic_pair P hμ hK hR hr.le hr.le (add_pos hr hr), Measure.volume_eq_prod,
    integral_prod_symm _ (integrable_heatKernel hμ hK (add_pos hr hr) v u)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [heatPoint_pairing P hμ hK hR hr v, spatialWeight, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
