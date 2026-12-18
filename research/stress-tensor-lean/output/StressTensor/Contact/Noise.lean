module

public import StressTensor.Contact.NoisePair
public import StressTensor.Contact.NoiseRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single integrated noise leg against all remaining exterior spins.
The estimate sums the absolute values over centers and labels. It is
uniform over every finite magnetic cover, with no geometric assumption
on that cover. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Agreement (translated_packet outerSize_bound physical_box_volume)
open StressTensor.Ward (Covers farWeight meshWeight)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {m s t : ℕ}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ} {ω η R B ε a h C Q : ℝ}
    {f : Fin m → RealTest}

theorem sum_at_centers (ha : 0 < a) (ha' : a ≤ 1) (hR : 1 ≤ R)
    (hC : 0 ≤ C) (hs : 0 < s)
    (hp : (s:ℝ)^(-3:ℝ) * ((t:ℝ)^3 * (a*t)^η) ≤ Q)
    (X : Site → Fin m → ℝ)
    (hx : ∀ x ∈ physicalBox R a, ∀ i, |X x i| ≤ C * a^3 * ((t:ℝ)^3 * (a*t)^η)) :
    (s:ℝ)^(-3:ℝ) * ∑ x ∈ physicalBox R a, ∑ i, |X x i| ≤
      C * (m:ℝ) * (2*R+1)^3 * Q := by
  have hr := zero_lt_one.trans_le hR
  have hq := (show 0 ≤ (s:ℝ)^(-3:ℝ) * ((t:ℝ)^3 * (a*t)^η) by positivity).trans hp
  have hv := physical_box_volume ha ha' hr.le
  calc
    _ ≤ (s:ℝ)^(-3:ℝ) * ∑ _x ∈ physicalBox R a, ∑ _i : Fin m,
        C * a^3 * ((t:ℝ)^3 * (a*t)^η) := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx' =>
        Finset.sum_le_sum fun i _ => hx x hx' i) (by positivity)
    _ = C * (m:ℝ) * (((physicalBox R a).card:ℝ)*a^3) *
        ((s:ℝ)^(-3:ℝ) * ((t:ℝ)^3 * (a*t)^η)) := by
      rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        nsmul_eq_mul]
      ring
    _ ≤ _ := by gcongr

/-- The original single-leg local reading can depend on both the test
center and the label. Neither the observations nor B are rescaled by
a stress normalization. -/
theorem noise_sum (h : IsMagneticCFTLimit ν z μ W Δ) (o : Origin ν) (hw : 0 < ω)
    (hm : 3*ω < o.exponent*(1-ω)) (hf : IsCompactFamily f)
    (hR : 1 ≤ R) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      let s := coarseSide y a⁻¹
      let M := coarseCutoff ω y
      let t := ⌊(s:ℝ)*M⌋₊ + 1
      ∀ D : Finset Site, Covers D a f →
      ∀ F : Site → Fin m → Observable,
      (∀ x ∈ physicalBox R a, ∀ i,
        SpinLocal (box t) (F x i) ∧
        ((∫ σ, F x i σ ∂ν.val.toMeasure) = 0 ∧ o.L (F x i) = 0) ∧
        Level ν (F x i) 1 (B * amplitude ν a (z a : ℝ) t)) →
      (s:ℝ)^(-3:ℝ) * ∑ x ∈ physicalBox R a, ∑ i,
        |∫ σ, shiftReading x (F x i) σ *
          (∏ j ∈ Finset.univ.erase i, reading D (farWeight x t (meshWeight z a (f j))) σ)
          ∂ν.val.toMeasure| ≤ ε := by
  obtain ⟨L,J,hRL,hf'⟩ := packet_cover hf R
  have hL := hf'.radius
  obtain ⟨c⟩ := magnetic_control ν m (show 1 ≤ 2*L+1 by linarith only [hL]) hf'.constant
  have hc := (noise_price_limit hm).const_mul (o.noiseCost c B * (m:ℝ) * (2*R+1)^3)
  rw [mul_zero] at hc
  have hω := noise_width hw o.exponent_pos hm
  filter_upwards [self_mem_nhdsWithin,hc.eventually_le_const hε,
    (coarse_radius_small hω).eventually_le_const zero_lt_one,
    (coarse_cutoff_large hw).eventually (eventually_ge_atTop 1)] with y hy he hu hM
  filter_upwards [self_mem_nhdsWithin,mesh_zero.eventually_le_const zero_lt_one,
    tendsto_inv_nhdsGT_zero.eventually (coarse_size_large hy),samples h (o.attach c)]
    with a ha ha' hh hp
  intro s M t D hD F hF
  change 0 < a at ha
  have ht : 0 < t := enclosure_pos _ _
  have hs := coarseSide_pos y a⁻¹
  have ht' : a*t ≤ 1 := (enclosure_size ha hh hM).trans hu
  have hv := enclosure_price ha hh hM o.exponent_pos
  obtain ⟨hn,hn'⟩ := outerSize_bound ha ha' hL
  refine (sum_at_centers ha ha' hR (o.noise_nonneg c hB) hs hv
    (fun x i => ∫ σ, shiftReading x (F x i) σ *
      (∏ j ∈ Finset.univ.erase i, reading D (farWeight x t (meshWeight z a (f j))) σ)
      ∂ν.val.toMeasure) ?_).trans he
  intro x hx i
  obtain ⟨hl,hz,hq⟩ := hF x hx i
  have hx' := mem_physicalBox ha ((norm_physicalBox ha (zero_le_one.trans hR) hx).trans hRL)
  rw [translated_pair ν z ha hf' hx' hD hl]
  exact noise_pair (hp _ hn hn' _ (translated_packet z x ha hf')) hl hz hB hq ht ht' _

end StressTensor.Contact
end
