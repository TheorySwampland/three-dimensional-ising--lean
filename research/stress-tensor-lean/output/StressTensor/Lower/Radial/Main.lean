module

public import StressTensor.Lower.Radial.Recover
import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel

/-! The separated Ward experiment yields the required exterior reading
before microscopic stress calibration. Inputs concern only a fixed radial
window and two positive, compact, disjoint magnetic tests. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ η : FieldLaw}
    {Δ c R : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (Q : Native.Shape hμ)
    (V : Point 2 → ℝ → Ambient μ) {S : Ward.Reading} {f g : RealTest} {v : Fin 3 → RealTest}
    {z : ℝ → NormalizationFactor} {W : WightmanFamily 2}

theorem pair_response
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q S c) (hs : PairSimilarity Δ S)
    (hp : Pair R f g) (hv : Velocity R v) (hz : S 2 0 ![f,g] = 0) :
    Tendsto (fun r => ∫ x, S 2 (Bump.tensor r x (strain v x)) ![f,g]) (𝓝[>] 0)
      (𝓝 (c^2 * ∫ x, pairing (((Q.point hcf).data V).stress x (R/2) (strain v x)) f g)) := by
  let hm := Magnetic.of_tangent hμ hcf
  have hc : Clear (strain v) ![f,g] (R/2) := fun _ hx i y hy =>
    lt_trans (by linarith only [hp.positive]) (hp.separated hv hx i y hy)
  have ht := (exterior hcf Q.window V hm hp.compact (Ward.strain_test hv.compact)
    (half_pos hp.positive) hc).const_mul (c^2)
  simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp.positive)]
    with r hr hr'
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport (strain v)
  · exact (scaled_pair hcf Q hu hs hr (remote_at hp hv (le_of_lt hr') hx)
      (strain v x) (Ward.strain_symm v x)).symm
  have he : Bump.tensor r x (strain v x) = 0 := by
    funext y
    rw [Bump.tensor_apply,image_eq_zero_of_notMem_tsupport hx,smul_zero]
    rfl
  dsimp only
  rw [he,hz,sample,image_eq_zero_of_notMem_tsupport hx,map_zero,map_zero,inner_zero_left,mul_zero]

theorem reads_of_integrated
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q S c) (hs : PairSimilarity Δ S)
    (hi : Integrated η S) (hc : 0 < c) (he : η = μ.map (fun φ => c • φ)) :
    Reads ((Q.point hcf).data V).stress := by
  intro R f g v hp hv
  obtain ⟨hz,ht⟩ := hi hp hv
  have hh := tendsto_nhds_unique ht (pair_response hcf Q V hu hs hp hv hz)
  rw [hp.response hv,he,mixedMoment_rescale] at hh
  rw [hp.response hv]
  exact mul_left_cancel₀ (pow_ne_zero 2 hc.ne') hh

theorem reads_of_separated
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q S c) (hs : PairSimilarity Δ S)
    (ho : Regular S) (hw : SeparatedWard η S)
    (hc : 0 < c) (he : η = μ.map (fun φ => c • φ)) :
    Reads ((Q.point hcf).data V).stress :=
  reads_of_integrated hcf Q V hu hs (ho.integrated hw) hc he

theorem reads_of_witness (hw : IsMagneticCFTLimit ν z η W Δ)
    (hu : UnitPair (Magnetic.of_tangent hμ hcf) Q S (Joint.probeScale η p))
    (hs : PairSimilarity Δ S) (ho : Regular S) (ht : SeparatedWard η S) :
    Reads ((Q.point hcf).data V).stress :=
  reads_of_separated hcf Q V hu hs ho ht
    (UniqueCFT.full_weak_limit_scale hw.1.1 hw.2.1.nonzero p).1
    (physical_law hμ hw.1.1 hw.2.1.nonzero)

end StressTensor.Lower.Radial
end
