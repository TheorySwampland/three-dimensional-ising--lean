module

public import StressTensor.Pointwise.Shift
public import StressTensor.Pointwise.Lattice.Depth
import StressTensor.Reflection.Translate

/-! Time contraction for a positive word in the mixed continuum kernels.
Translate each entire sampled stencil by the same integer number of steps.
The translated coordinates need only approach their target positions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open StressTensor.Reflection
open scoped Topology

namespace Lattice

variable {k : ℕ} {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel}

/-- Sample the unshifted positions just once. -/
def sites (x : Config 2 k) (a : ℝ) (n : ℕ) (i : Fin k) : Site := sample x a i + step n

theorem word_depth (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (u v : PositiveWord) (i j : ℕ) :
    depthPair ν (word z ℓ a u) (word z ℓ a v) i j =
    latticeMoment ν z ℓ a
      (Fin.append (mirror ∘ sites u.x a i) (sites v.x a j))
      (Fin.append (mirror ∘ sites u.y a i) (sites v.y a j))
      (Fin.append (fun d => transform (Matrix.diagonal timeSign) (u.polarization d))
        v.polarization) := by
  unfold depthPair latticeMoment
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have ht (x : Site) : latticeTensor ℓ (fun y => σ (mirror (y + step i))) x =
      latticeTensor ℓ (σ ∘ mirror) (x + step i) := (tensor_translate ℓ (σ ∘ mirror) x _).symm
  simp only [word, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply,
    sites, ht, mirror_contract, ← tensor_translate, spinValue]
  ring

theorem floor_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun a => a * (⌊t / a⌋₊ : ℝ)) (𝓝[>] 0) (𝓝 t) := by
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have hl : Tendsto (fun a : ℝ => t - a) (𝓝[>] 0) (𝓝 t) := by simpa using ha.const_sub t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [hp] with a h
    have h₁ := (div_lt_iff₀' h).mp (Nat.lt_floor_add_one (t / a))
    rw [mul_add, mul_one] at h₁
    exact (sub_lt_iff_lt_add.mpr h₁).le
  filter_upwards [hp] with a h
  exact (le_div_iff₀' h).mp (Nat.floor_le (div_nonneg ht h.le))

theorem site_limit (x : Config 2 k) {t : ℝ} (ht : 0 ≤ t) (i : Fin k) :
    Tendsto (fun a => latticePoint a (sites x a ⌊t / a⌋₊ i)) (𝓝[>] 0)
      (𝓝 (x i + Pi.single 0 t)) := by
  have hs := sample_tendsto (x := x) (p := sample x) (fun _ h => nearest x h) i
  have hstep : Tendsto (fun a => latticePoint a (step ⌊t / a⌋₊)) (𝓝[>] 0)
      (𝓝 (Pi.single 0 t : Point 2)) := by
    refine tendsto_pi_nhds.mpr fun d => ?_
    by_cases hd : d = 0
    · subst d
      simpa only [latticePoint, step, Pi.single_eq_same, Int.cast_natCast] using floor_limit ht
    simp [latticePoint, step, hd]
  refine (hs.add hstep).congr fun a => ?_
  ext d
  simp [sites, latticePoint, mul_add]

theorem reflected_limit {p : ℝ → Site} {x : Point 2}
    (hp : Tendsto (fun a => latticePoint a (p a)) (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun a => latticePoint a (mirror (p a))) (𝓝[>] 0) (𝓝 (timeReflection 2 x)) := by
  refine tendsto_pi_nhds.mpr fun d => ?_
  have hd := tendsto_pi_nhds.mp hp d
  by_cases h : d = 0
  · simpa [latticePoint, mirror, h, timeReflection] using hd.neg
  simpa [latticePoint, mirror, h, timeReflection] using hd

theorem pair_site_limit {m : ℕ} (x : Config 2 k) (y : Config 2 m)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (i : Fin (k + m)) :
    Tendsto (fun a => latticePoint a
      (Fin.append (mirror ∘ sites x a ⌊s / a⌋₊) (sites y a ⌊t / a⌋₊) i)) (𝓝[>] 0)
      (𝓝 (Fin.append (timeReflectionN 2 (fun l => x l + Pi.single 0 s))
        (fun l => y l + Pi.single 0 t) i)) := by
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left, Function.comp_apply, timeReflectionN]
    exact reflected_limit (site_limit x hs i)
  | right j =>
    simp only [Fin.append_right]
    exact site_limit y ht j

theorem depth_limit (h : MovingLimit ν z ℓ K) (u v : PositiveWord)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto (fun a => depthPair ν (word z ℓ a u) (word z ℓ a v) ⌊s / a⌋₊ ⌊t / a⌋₊)
      (𝓝[>] 0) (𝓝 (reflectedPairing K (shift u s hs) (shift v t ht))) := by
  simp only [word_depth]
  exact h _ _ _ _ (mirror_separated (shift u s hs) (shift v t ht))
    (Fin.append (fun d => transform (Matrix.diagonal timeSign) (u.polarization d))
      v.polarization)
    (fun a => Fin.append (mirror ∘ sites u.x a ⌊s / a⌋₊) (sites v.x a ⌊t / a⌋₊))
    (fun a => Fin.append (mirror ∘ sites u.y a ⌊s / a⌋₊) (sites v.y a ⌊t / a⌋₊))
    (pair_site_limit u.x v.x hs ht) (pair_site_limit u.y v.y hs ht)

/-- Contraction at one mesh, simultaneously for all integer depths. -/
theorem word_antitone (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (w : PositiveWord) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Antitone (fun n => depthPair ν (word z ℓ a w) (word z ℓ a w) n n) := by
  filter_upwards [positive_word z ℓ w] with a h
  exact depth_antitone ν (lattice_reading_local z ℓ a (sample w.x a) (sample w.y a)
    w.polarization) (continuous_word z ℓ a w) h

end Lattice

theorem shift_bound {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} (h : MovingLimit ν z ℓ K) (w : PositiveWord) (t : ℝ) (ht : 0 ≤ t) :
    reflectedPairing K (shift w t ht) (shift w t ht) ≤ reflectedPairing K w w := by
  refine le_of_tendsto_of_tendsto (Lattice.depth_limit h w w ht ht)
    (pair_limit h.separated w w) ?_
  filter_upwards [Lattice.word_antitone ν z ℓ w] with a ha
  have he : Lattice.step 0 = 0 := by ext d; simp [Lattice.step]
  simpa only [Lattice.depthPair, he, add_zero, pair, Function.comp_def] using ha
    (Nat.zero_le ⌊t / a⌋₊)

end StressTensor.Pointwise
end
