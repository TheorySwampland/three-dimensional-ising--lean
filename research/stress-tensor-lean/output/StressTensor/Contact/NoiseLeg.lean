module

public import StressTensor.Contact.LegPair
import Mathlib.Tactic.Linarith

/-! Sum the true single-noise-leg term at all centers. The sole
observable input is the second moment of the actual noisy increment.
No neutral or projected bound remains to be supplied. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Agreement (translated_packet outerSize_bound)
open StressTensor.Ward (Covers noise noiseLeg farWeight meshWeight)
open StressTensor.Affine (domain noisy)
open UniqueCFT.Observation (L2Bound)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {m : ℕ}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ} {ω R B ε : ℝ}
    {H : Point 2 → Tensor} {f : Fin m → RealTest}

theorem noise_leg_sum (h : IsMagneticCFTLimit ν z μ W Δ) (o : Origin ν) (hw : 0 < ω)
    (hm : 3*ω < o.exponent*(1-ω)) (hf : IsCompactFamily f) (_hH : IsTensorTest H)
    (ht : ∀ x, (H x).trace = 0) (hR : 1 ≤ R) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      let s := coarseSide y a⁻¹
      let M := coarseCutoff ω y
      let t := ⌊(s:ℝ)*M⌋₊ + 1
      ∀ D : Finset Site, Covers D a f →
      (∀ x ∈ physicalBox R a,
        let E := translate x (domain s M)
        L2Bound (ν.val.toMeasure.prod (noise E))
          (fun p => noisy ν E s x (H (latticePoint a x)) p.1 p.2) B) →
      (s:ℝ)^(-3:ℝ) * ∑ x ∈ physicalBox R a, ∑ i,
        |∫ σ, noiseLeg ν (translate x (domain s M)) s x (H (latticePoint a x))
          (meshWeight z a (f i)) σ *
          (∏ j ∈ Finset.univ.erase i, reading D (farWeight x t (meshWeight z a (f j))) σ)
          ∂ν.val.toMeasure| ≤ ε := by
  obtain ⟨L,J,hRL,hf'⟩ := packet_cover hf R
  have hL := hf'.radius
  have hJ := zero_lt_one.trans_le hf'.constant
  obtain ⟨c⟩ := magnetic_control ν m (show 1 ≤ 2*L+1 by linarith only [hL]) hf'.constant
  obtain ⟨C,hC,hc⟩ := detector_bound ν
  have hl := (noise_price_limit hm).const_mul (o.legCost c (B*C*J) * (m:ℝ) * (2*R+1)^3)
  rw [mul_zero] at hl
  have hω := noise_width hw o.exponent_pos hm
  filter_upwards [self_mem_nhdsWithin,hl.eventually_le_const hε,
    (coarse_radius_small hω).eventually_le_const zero_lt_one,
    (coarse_cutoff_large hw).eventually (eventually_ge_atTop 1)] with y hy he hu hM
  filter_upwards [self_mem_nhdsWithin,mesh_zero.eventually_le_const zero_lt_one,
    tendsto_inv_nhdsGT_zero.eventually (coarse_size_large hy),samples h (o.attach c)]
    with a ha ha' hh hp
  intro s M t D hD hF
  change 0 < a at ha
  have hs := coarseSide_odd y a⁻¹
  have ht' : a*t ≤ 1 := (enclosure_size ha hh hM).trans hu
  have hv := enclosure_price ha hh hM o.exponent_pos
  obtain ⟨hn,hn'⟩ := outerSize_bound ha ha' hL
  refine (sum_at_centers ha ha' hR (o.leg_nonneg c (by positivity : 0 < B*C*J)) hs.pos hv
    (fun x i => ∫ σ, noiseLeg ν (translate x (domain s M)) s x (H (latticePoint a x))
      (meshWeight z a (f i)) σ * farProduct z a f D x t (Finset.univ.erase i) σ
      ∂ν.val.toMeasure) ?_).trans he
  intro x hx i
  have hx' := mem_physicalBox ha ((norm_physicalBox ha (zero_le_one.trans hR) hx).trans hRL)
  exact actual_noise_pair (hp _ hn hn' _ (translated_packet z x ha hf')) hf' hx' hD
    hB hC hc hs hM ht' (ht _) (hF x hx) i _

end StressTensor.Contact
end
