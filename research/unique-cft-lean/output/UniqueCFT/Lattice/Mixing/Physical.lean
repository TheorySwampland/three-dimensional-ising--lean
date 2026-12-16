module

public import UniqueCFT.Lattice.Mixing.Measure
public import UniqueCFT.Lattice.Mixing.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local mixing at moving physical scales

Each estimate uses the infinite-volume critical spin law before passage
to the field limit. Only one scale-covariant tangent is assumed. After
the physical radii are fixed, the estimates hold simultaneously for all
centers, finite records, and local tests on each sufficiently fine mesh.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open Filter QFTInfra.Foundation
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.BoxHit (density density_pos)
open Observation (MixingBound)

lemma eventually_separated_radii {a : ℕ → ℝ} (ha : IsVanishingMesh a)
    {r R : ℕ → ℕ} {r₀ R₀ : ℝ} (hr : 0 < r₀) (hR : 0 < R₀)
    {b : ℕ} (hsep : (b : ℝ) * r₀ < R₀)
    (tr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 r₀))
    (tR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 R₀)) :
    ∀ᶠ n in atTop, 0 < r n ∧ 0 < R n ∧ b * r n ≤ R n ∧
      (r n : ℝ) / (R n : ℝ) ≤ 2 * (r₀ / R₀) := by
  obtain ⟨m, hm, hm'⟩ := exists_between hsep
  have hx := div_pos hr hR
  filter_upwards [eventually_radius_pos hr tr, eventually_radius_pos hR tR,
    (tr.const_mul (b : ℝ)).eventually_le_const hm, tR.eventually_const_le hm',
    (tr.div tR hR.ne').eventually_le_const (show r₀ / R₀ < 2 * (r₀ / R₀) by linarith)]
    with n hnr hnR h₁ h₂ h₃
  refine ⟨hnr, hnR, ?_, ?_⟩
  · have hs : a n * (↑(b * r n) : ℝ) ≤ a n * (R n : ℝ) := by
      rw [Nat.cast_mul, mul_left_comm]
      exact h₁.trans h₂
    exact_mod_cast le_of_mul_le_mul_left hs (ha.1 n)
  · rwa [Pi.div_apply, mul_div_mul_left _ _ (ha.1 n).ne'] at h₃

private lemma gain_cost {A C x y d Δ j : ℝ} (hA : 0 < A)
    (hy : 0 < y) (hd : 0 ≤ d) (hxy : x ≤ 2 * y)
    (hdy : d ≤ C * y ^ (2 * Δ)) (hj : j = 0 ∨ j = 1) :
    A * x ^ j * d ≤ (A * 2 * C) * y ^ (2 * Δ + j) := by
  have hj' : x ^ j ≤ 2 * y ^ j := by
    rcases hj with rfl | rfl
    · norm_num
    · simpa using hxy
  rw [Real.rpow_add hy]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hj' hA.le) hdy hd
    (mul_nonneg hA.le (mul_nonneg (by norm_num) (Real.rpow_nonneg hy.le _)))).trans_eq ?_
  ring

/-- The first-moment estimate between an even reading and the exterior.
The mirror order `j` is zero in general and one for an odd reflection. -/
theorem exists_physical_exterior (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        {K : CorrelationKernel} {Δ : ℝ},
      IsSubsequentialScalingLimit ν p a μ → IsScaleCovariant μ Δ →
      RepresentsSeparatedMoments μ K → ∀ {r R : ℕ → ℕ} {r₀ R₀ : ℝ},
      0 < r₀ → 0 < R₀ → (b : ℝ) * r₀ < R₀ →
      Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 r₀) →
      Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 R₀) →
      ∀ᶠ n in atTop, ∀ (o : Site) (S T : Finset Site),
        (∀ x ∈ S, latticeRadius (x - o) ≤ r n) →
        (∀ x ∈ T, R n ≤ latticeRadius (x - o)) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (fun x => !σ x) = F σ) → ∀ j : ℝ,
        (j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection o i) = -F σ)) →
        MixingBound ν.val.toMeasure F H (C * (r₀ / R₀) ^ (2 * Δ + j)) := by
  obtain ⟨b, A, hb, hA, h⟩ := exists_measure_exterior ν
  obtain ⟨C, hC, hd⟩ := exists_density_ratio_power ν
  refine ⟨b, A * 2 * C, hb, by positivity, ?_⟩
  intro p a μ K Δ hμ hs hK r R r₀ R₀ hr hR hsep tr tR
  filter_upwards [eventually_separated_radii hμ.1 hr hR hsep tr tR,
    hd hμ hs hK hr hR tr tR] with n hn hdn
  obtain ⟨hrn, hRn, hsep', hxy⟩ := hn
  intro o S T hS hT F H lf lh ef j hj
  exact (h o _ _ hrn hsep' S T hS hT F H lf lh ef j hj).mono
    (gain_cost hA (div_pos hr hR)
      (div_nonneg (density_pos ν hRn).le (density_pos ν hrn).le)
      hxy hdn (hj.imp_right And.left))

/-- Two even readings in separate cubes. The centers are chosen after
the mesh threshold and may depend on the lattice spacing. -/
theorem exists_physical_boxes (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
        {K : CorrelationKernel} {Δ : ℝ},
      IsSubsequentialScalingLimit ν p a μ → IsScaleCovariant μ Δ →
      RepresentsSeparatedMoments μ K → ∀ {r l R : ℕ → ℕ} {r₀ l₀ R₀ : ℝ},
      0 < r₀ → 0 < l₀ → 0 < R₀ → (b : ℝ) * r₀ < R₀ → (b : ℝ) * l₀ < R₀ →
      Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 r₀) →
      Tendsto (fun n => a n * (l n : ℝ)) atTop (𝓝 l₀) →
      Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 R₀) →
      ∀ᶠ n in atTop, ∀ (o p : Site), 2 * R n ≤ latticeRadius (p - o) →
      ∀ S T : Finset Site, (∀ x ∈ S, latticeRadius (x - o) ≤ r n) →
        (∀ x ∈ T, latticeRadius (x - p) ≤ l n) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, F (fun x => !σ x) = F σ) → (∀ σ, H (fun x => !σ x) = H σ) → ∀ j : ℝ,
        (j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection o i) = -F σ)) →
        MixingBound ν.val.toMeasure F H
          (C * (r₀ / R₀) ^ (2 * Δ + j) * (l₀ / R₀) ^ (2 * Δ)) := by
  obtain ⟨b, A, hb, hA, h⟩ := exists_measure_boxes ν
  obtain ⟨C, hC, hd⟩ := exists_density_ratio_power ν
  refine ⟨b, A * 2 * C * C, hb, by positivity, ?_⟩
  intro p a μ K Δ hμ hs hK r l R r₀ l₀ R₀ hr hl hR hsep hsep' tr tl tR
  filter_upwards [eventually_separated_radii hμ.1 hr hR hsep tr tR,
    eventually_separated_radii hμ.1 hl hR hsep' tl tR,
    hd hμ hs hK hr hR tr tR, hd hμ hs hK hl hR tl tR] with n hn hn' hdn hdn'
  obtain ⟨hrn, hRn, hbr, hxy⟩ := hn
  obtain ⟨hln, _, hbl, _⟩ := hn'
  intro o q hdist S T hS hT F H lf lh ef eh j hj
  apply (h o q _ _ _ hrn hln hbr hbl hdist S T hS hT F H lf lh ef eh j hj).mono
  have hfirst := gain_cost hA (div_pos hr hR)
    (div_nonneg (density_pos ν hRn).le (density_pos ν hrn).le)
    hxy hdn (hj.imp_right And.left)
  refine (mul_le_mul hfirst hdn' (div_nonneg (density_pos ν hRn).le
    (density_pos ν hln).le) (by positivity)).trans_eq ?_
  ring

end UniqueCFT.Mixing

end
