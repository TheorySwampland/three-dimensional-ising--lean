module

public import StressTensor.IsingIII.Collision.Fusion.Pair
public import StressTensor.IsingIII.Collision.Fusion.Compact
import StressTensor.IsingIII.OPE.Uniform

/-! Reflected four-point collisions on compact subsets of the separated
region. The exterior points and the displacement may all vary. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Fusion

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ} {K : CorrelationKernel}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

/-- Uniform on every compact family with nonzero displacement and three
separated limiting centers. No sign or direction restriction on the
third coordinate of the displacement is needed. -/
theorem uniform (h : IsMagneticCFTLimit ν z μ R Δ) (hK : RepresentsSeparatedMoments μ K)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {S : Set Space} (hc : IsCompact S) (hs : S ⊆ region) :
    TendstoUniformlyOn (contrast K Δ) (profile Δ C) (𝓝[>] (0 : ℝ)) S := by
  obtain ⟨M, hM, hb⟩ := radius_bound hc hs (3 - 2 * Δ)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hp := OPE.uniform_pair_estimate h hℓ hC hT (background '' S)
    (compact_background hc) (separated_background hs) (ε / M) (div_pos hε hM)
  filter_upwards [at_full_distance hc hs hp, self_mem_nhdsWithin] with t hpair ht x hx
  have hu := UniqueCFT.radius_pos_of_ne _ (hs hx).1
  have hv : 0 < radius (reflect (x 1)) := by rwa [radius_reflect]
  obtain ⟨hsep, hbound⟩ := hpair x hx (x 0) Fin.elim0 ![x 2, x 3] Fin.elim0
    (Set.mem_image_of_mem background hx)
  have he := hbound _ _ (radius_direction hu) (radius_direction hv)
  rw [dist_comm, Real.dist_eq, contrast_eq h hK hT.separatedLimit ht hu hsep,
    profile_eq hT.magneticThreePoint C (hs hx), ← mul_sub, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hu _)]
  exact (mul_le_mul_of_nonneg_right (hb x hx) (abs_nonneg _)).trans_lt
    ((lt_div_iff₀' hM).mp he)

end StressTensor.IsingIII.Collision.Fusion
end
