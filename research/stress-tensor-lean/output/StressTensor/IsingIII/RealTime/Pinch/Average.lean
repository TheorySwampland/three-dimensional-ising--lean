module

public import StressTensor.IsingIII.RealTime.Pinch.Basic

/-! A continuous vector integrand can be tested against shrinking
unit bumps while the center and the input vector also vary. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Pinch

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {c : ι → Point 2} {u : ι → X}
    {q : Point 2} {x : X}

omit [CompleteSpace F] in
theorem average_integrable {ε : ℝ} (hε : 0 < ε) (q : Point 2) {g : Point 2 → F}
    (hg : Continuous g) : Integrable (fun z => Bump.centered ε q z • g z) :=
  ((Bump.centered ε q).continuous.smul hg).integrable_of_hasCompactSupport
    (Bump.centered_compact hε q).smul_right

theorem average_tendsto (hr : Tendsto r l (𝓝[>] 0)) (hc : Tendsto c l (𝓝 q))
    (hu : Tendsto u l (𝓝 x)) {g : Point 2 × X → F} (hg : Continuous g) :
    Tendsto (fun i => ∫ z, Bump.centered (r i) (c i) z • g (z, u i)) l (𝓝 (g (q, x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    (hg.continuousAt (x := (q,x))) _ (half_pos hε)
  have hp : ∀ᶠ i in l, 0 < r i := hr.eventually self_mem_nhdsWithin
  filter_upwards [hp, (tendsto_nhdsWithin_iff.mp hr).1.eventually_lt_const (half_pos hδ),
    Metric.tendsto_nhds.mp hc _ (half_pos hδ), Metric.tendsto_nhds.mp hu _ hδ]
    with i hi hr' hc' hu'
  have hb := Bump.centered_unit hi (c i)
  have hf : Integrable (fun z => Bump.centered (r i) (c i) z • g (z, u i)) :=
    average_integrable hi (c i) (hg.comp (continuous_id.prodMk (continuous_const (y := u i))))
  have h₀ := average_integrable hi (c i) (continuous_const (y := g (q,x)))
  have he : (∫ z, Bump.centered (r i) (c i) z • g (z, u i)) - g (q,x) =
      ∫ z, Bump.centered (r i) (c i) z • (g (z, u i) - g (q,x)) := by
    simp_rw [smul_sub]
    rw [integral_sub hf h₀, integral_smul_const, hb.mass, one_smul]
  rw [dist_eq_norm, he]
  have hint := (Bump.centered (r i) (c i)).continuous.integrable_of_hasCompactSupport
    (μ := volume) hb.hasCompactSupport
  refine (norm_integral_le_of_norm_le (hint.mul_const (ε/2))
    (Eventually.of_forall fun z => ?_)).trans_lt ?_
  · by_cases hz : Bump.centered (r i) (c i) z = 0
    · simp [hz]
    rw [norm_smul, Real.norm_of_nonneg (hb.nonneg z), ← dist_eq_norm]
    refine mul_le_mul_of_nonneg_left (hd ?_).le (hb.nonneg z)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_triangle z (c i) q).trans_lt ?_, hu'⟩
    exact (add_lt_add ((Metric.mem_closedBall.mp (hb.support hz)).trans_lt hr') hc').trans_eq
      (add_halves δ)
  · rw [integral_mul_const, hb.mass, one_mul]
    exact half_lt_self hε

end StressTensor.IsingIII.RealTime.Pinch
end
