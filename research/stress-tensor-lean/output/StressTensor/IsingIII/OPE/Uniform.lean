module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Definition
public import StressTensor.Primary.Basic
import StressTensor.IsingIII.OPE.Difference
import StressTensor.IsingIII.OPE.Compact
import UniqueCFT.Analysis.Multiplicative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform magnetic pair extraction at full separation. The common
threshold also keeps every pair off the collision diagonals, which
allows integration against measures on directions. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open MagneticPair
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {k m : ℕ}

private theorem full_error (hC : 0 < C) (Δ : ℝ) (K : MixedKernel)
    (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor) (p e f : Point 2) (r : ℝ) :
    pairError Δ (-(3 * Δ) / (Real.pi * C)) K x y A p e f (r / 2) / 8 =
      (normalizedPair Δ K x y A p e r - normalizedPair Δ K x y A p f r) / r ^ 3 -
        (-(3 * Δ) / (8 * Real.pi * C)) * Primary.head K x y A p (Primary.shear e f) := by
  have hcoef (v : ℝ) : -(3 * Δ) / (Real.pi * C) * v / 8 =
      -(3 * Δ) / (8 * Real.pi * C) * v := by
    field_simp [hC.ne', Real.pi_pos.ne']
  rw [pairError, sub_div, hcoef]
  congr 1
  simp only [Primary.pair, normalizedPair, mul_div_cancel₀ r two_ne_zero,
    sub_sub_sub_cancel_right, div_pow, div_div_eq_mul_div]
  ring

/-- One scale for all centers, separated backgrounds, polarizations and
directions in the indicated family. The two directions may be parallel. -/
theorem uniform_pair_estimate (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (S : Set (Point 2 × Config 2 k × Config 2 m × (Fin k → Tensor))) (hc : IsCompact S)
    (hs : ∀ p x y A, (p,x,y,A) ∈ S → IsSeparated (Fin.cons p x) y) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p x y A, (p,x,y,A) ∈ S →
      (∀ f : Point 2, radius f = 1 →
        IsSeparated x (Fin.cons (p + (r / 2) • f) (Fin.cons (p - (r / 2) • f) y))) ∧
      ∀ e f : Point 2, radius e = 1 → radius f = 1 →
        |(normalizedPair Δ T.kernel x y A p e r - normalizedPair Δ T.kernel x y A p f r) / r ^ 3 -
          (-(3 * Δ) / (8 * Real.pi * C)) * Primary.head T.kernel x y A p (Primary.shear e f)| < ε := by
  obtain ⟨η,D,hd⟩ := exterior_of_stress h hℓ hT
  obtain ⟨ρ,hρ,hroom⟩ := compact_room hc hs
  obtain ⟨U,hU,hA⟩ := compact_polarizations hc
  have hhalf : Tendsto (fun r : ℝ => r / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [inv_mul_eq_div] using
      UniqueCFT.tendsto_pos_mul_zero (inv_pos.mpr (show (0 : ℝ) < 2 from zero_lt_two))
  have h8 : (0 : ℝ) < 8 := by norm_num
  have ht := hd.eventually_pair_lt k m hρ hU (mul_pos hε h8)
  filter_upwards [hhalf.eventually ht, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hρ)] with r hr hpos hsmall p x y A hq
  have hroom' := hroom p x y A hq
  constructor
  · intro f hf
    exact separated_iff.mpr (Sum.elim_injective.mp
      (hroom'.pair hf (half_pos hpos) (div_lt_div_of_pos_right hsmall zero_lt_two)).injective)
  intro e f he hf
  rw [← full_error hC, abs_div, abs_of_pos h8, div_lt_iff₀ h8]
  exact hr p x y A hroom' (hA p x y A hq) e f he hf

/-- Fixed-center form for integrating over a compact family of mixed
backgrounds. The stress polarizations can vary with the positions. -/
theorem tendsto_uniformlyOn_pair (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (p : Point 2) (S : Set (Config 2 k × Config 2 m × (Fin k → Tensor))) (hS : IsCompact S)
    (hs : ∀ q ∈ S, IsSeparated (Fin.cons p q.1) q.2.1)
    (e f : Point 2) (he : radius e = 1) (hf : radius f = 1) :
    TendstoUniformlyOn (fun r q =>
      (normalizedPair Δ T.kernel q.1 q.2.1 q.2.2 p e r -
        normalizedPair Δ T.kernel q.1 q.2.1 q.2.2 p f r) / r ^ 3)
      (fun q => -(3 * Δ) / (8 * Real.pi * C) *
        T.kernel (k + 1) m (Fin.cons p q.1) q.2.1 (Fin.cons (Primary.shear e f) q.2.2))
      (𝓝[>] 0) S := by
  have hsep : ∀ b x y A, (b,x,y,A) ∈ ({p} ×ˢ S) → IsSeparated (Fin.cons b x) y := by
    intro b x y A hb
    obtain ⟨rfl,hq⟩ := Set.mem_prod.mp hb
    exact hs (x,y,A) hq
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [uniform_pair_estimate h hℓ hC hT ({p} ×ˢ S)
    (isCompact_singleton.prod hS) hsep ε hε] with r hr q hq
  rw [dist_comm, Real.dist_eq]
  exact (hr p q.1 q.2.1 q.2.2 ⟨rfl,hq⟩).2 e f he hf

end StressTensor.IsingIII.OPE
