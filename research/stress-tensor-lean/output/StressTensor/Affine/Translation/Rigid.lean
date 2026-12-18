module

public import StressTensor.Affine.Translation.Center

/-! Vanishing of the entire rigid translation channel of the Ward
comparison. The velocity may be nonzero on boundary cells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Contact (coarseSide_pos physicalBox)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ R h K : ℝ} {m : ℕ}

theorem small_constant (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) (f : Fin m → RealTest)
    {v : ℝ → Site → Point 2} (hK : 0 ≤ K)
    (hv : ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ x i, |v a x i| ≤ K * (width h a:ℝ)) :
    Small ν z f R h (fun a x => (fun _ => v a x, 0)) := by
  obtain ⟨p,hp,hu⟩ := physical_score hc hR hh hh' f
  refine ⟨fun a => 3*K*p a, by simpa only [mul_zero] using hp.const_mul (3*K), ?_⟩
  filter_upwards [hu,hv] with a hscore hav o j A
  have hs : 0 < (width h a:ℝ) := by exact_mod_cast coarseSide_pos h a⁻¹
  rw [rawPair_integral]
  exact constant_pair hs hK (hav _) (Ward.sample_l2 ν _ _ _) (hscore o.val A)

theorem rigid_small (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Small ν z f R h (fun a => Ward.rigid a v) := by
  obtain ⟨M,hM,hv,_⟩ := bounded_family v
  refine small_constant hc hR hh hh' f (v := fun a => Ward.latticeVelocity a v)
    (show 0 ≤ 2*M/h by positivity) ?_
  filter_upwards [mesh_geometry hR hh hh' zero_lt_one] with a hg x i
  have ha := hg.1
  have hs := hg.2.2.2.2.1
  rw [Ward.latticeVelocity, abs_div, abs_of_pos ha]
  refine (div_le_div_of_nonneg_right (hv i _) ha.le).trans ?_
  rw [div_le_iff₀ ha, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hh]
  nlinarith only [mul_le_mul_of_nonneg_left hs hM.le]

theorem rigid_limit (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Tendsto (Ward.grid ν z f R (fun a => Ward.rigid a v) h) (𝓝[>] 0) (𝓝 0) :=
  Small.grid hc hR hh hh' (rigid_small hc hR hh hh' _ v) (rigid_small hc hR hh hh' f v)

theorem rigid_vanishes (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (f : Fin m → RealTest) (v : Fin 3 → RealTest) :
    Ward.Vanishes (Ward.grid ν z f R (fun a => Ward.rigid a v)) := by
  apply Ward.Vanishes.fixed
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with w hw hw'
  exact rigid_limit hc hR hw hw' f v

end StressTensor.Affine.Translation
end
