module

public import StressTensor.Joint.Fusion.Pair
import Mathlib.Tactic.Ring

/-! A single exterior error controls all mixed backgrounds with the
same separation radius. Only the norms of their test vectors enter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (Ambient localSpace bounded_product_bound)
open Joint
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {D : ShellData μ} {K : MixedKernel} {k m : ℕ}
    {x : Config 2 k} {y : Config 2 m} {A : Fin k → Tensor}
    {p e f : Point 2} {ρ s Δ c B ε : ℝ}

/-- Half-separation error before pairing with any background. -/
def shellError (D : ShellData μ) (Δ c ρ : ℝ) (p e f : Point 2) (s : ℝ) : Ambient μ :=
  ((2 * s) ^ (2 * Δ) / s ^ 3) • (D.pairForecast p e s ρ - D.pairForecast p f s ρ) -
    c • D.stress p ρ (Primary.shear e f)

def pairError (Δ c : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (p e f : Point 2) (s : ℝ) : ℝ :=
  (Primary.pair Δ K x y A p e s - Primary.pair Δ K x y A p f s) / s ^ 3 -
    c * Primary.head K x y A p (Primary.shear e f)

theorem separated_of_room (h : Room x y p ρ) : IsSeparated (Fin.cons p x) y := by
  have hd : DisjointRadii (Sum.elim (Fin.cons p x) y) (fun _ => ρ) :=
    ⟨fun _ => h.pos, fun i j hij => by simpa only [two_mul] using h.apart i j hij⟩
  exact separated_iff.mpr (Sum.elim_injective.mp hd.injective)

/-- The product bound includes the empty background. The exceptional
null sets can depend on the configuration and on the polarization. -/
theorem test_norm_le {G : Ambient μ}
    (hG : G =ᵐ[μ.toMeasure] fun φ => ∏ i, D.slot x y A ρ i φ)
    (hB : 0 ≤ B) (hb : ∀ i, ∀ᵐ φ ∂μ.toMeasure, |D.slot x y A ρ i φ| ≤ B) :
    ‖G‖ ≤ B ^ (k + m) := by
  have ha : ∀ᵐ φ ∂μ.toMeasure, ‖G φ‖ ≤ B ^ (k + m) := by
    filter_upwards [hG, bounded_product_bound Finset.univ (D.slot x y A ρ)
      (fun _ => B) hb] with φ hg hc
    rw [Real.norm_eq_abs, hg]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] using hc
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (pow_nonneg hB (k + m)) ha

theorem pairError_eq_inner (hc : Coherent D) (hK : Represents D K)
    (h : Room x y p ρ) {G : Ambient μ} (hu : G ∈ localSpace μ (exterior p ρ))
    (hG : G =ᵐ[μ.toMeasure] fun φ => ∏ i, D.slot x y A ρ i φ)
    (he : radius e = 1) (hf : radius f = 1) (hs : 0 < s) (hs' : s < ρ / 2) :
    pairError Δ c K x y A p e f s = ⟪shellError D Δ c ρ p e f s, G⟫ := by
  rw [pairError, shellError, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_left, Primary.pair, Primary.pair, h.magnetic hc hK hu hG he hs hs',
    h.magnetic hc hK hu hG hf hs hs', h.head (separated_of_room h) hK hG]
  ring

theorem pairError_le (hc : Coherent D) (hK : Represents D K) (h : Room x y p ρ)
    (hB : 0 ≤ B) (hb : ∀ i, ∀ᵐ φ ∂μ.toMeasure, |D.slot x y A ρ i φ| ≤ B)
    (he : radius e = 1) (hf : radius f = 1) (hs : 0 < s) (hs' : s < ρ / 2) :
    |pairError Δ c K x y A p e f s| ≤ ‖shellError D Δ c ρ p e f s‖ * B ^ (k + m) := by
  obtain ⟨G,hu,hG⟩ := h.test hc A
  rw [pairError_eq_inner hc hK h hu hG he hf hs hs', ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (test_norm_le hG hB hb) (norm_nonneg _))

theorem tendsto_shellError (hfu : ShellFusion D Δ c) (p : Point 2) (hρ : 0 < ρ)
    (he : radius e = 1) (hf : radius f = 1) (hef : e ⬝ᵥ f = 0) :
    Tendsto (shellError D Δ c ρ p e f) (𝓝[>] 0) (𝓝 0) := by
  have ht := (hfu p ρ hρ e f he hf hef).sub_const (c • D.stress p ρ (Primary.shear e f))
  rw [sub_self] at ht
  exact ht

/-- One threshold works for all configurations admitting the indicated
slot bound on a fixed exterior shell. -/
theorem eventually_pairError_lt (hc : Coherent D) (hK : Represents D K)
    (hfu : ShellFusion D Δ c) (k m : ℕ) (p : Point 2) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (he : radius e = 1) (hf : radius f = 1) (hef : e ⬝ᵥ f = 0) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor),
      Room x y p ρ → (∀ i, ∀ᵐ φ ∂μ.toMeasure, |D.slot x y A ρ i φ| ≤ B) →
        |pairError Δ c K x y A p e f s| < ε := by
  have ht := (tendsto_shellError hfu p hρ he hf hef).norm.mul_const (B ^ (k + m))
  rw [norm_zero, zero_mul] at ht
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hρ)), ht.eventually_lt_const hε] with s hs hs' hsmall x y A h hb
  exact (pairError_le hc hK h hB hb he hf hs hs').trans_lt hsmall

end StressTensor.IsingIII.OPE
end
