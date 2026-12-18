module

public import StressTensor.Pointwise.Lattice.Main

/-! Contraction already follows from the nearest-site quantifier of the
original challenge. Choose the spacings t/n so that the common translation
is exactly n lattice steps. Ties at the original positions remain ties. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflectionN)
open StressTensor.Reflection
open scoped Topology

namespace Lattice

variable {k : ℕ}

private def aligned (x : Config 2 k) (t a : ℝ) : Fin k → Site :=
  if a * (⌊t / a⌋₊ : ℝ) = t then sites x a ⌊t / a⌋₊ else sample (fun i => x i + Pi.single 0 t) a

private theorem aligned_nearest (x : Config 2 k) (t : ℝ) {a : ℝ} (ha : 0 < a) :
    IsNearest a (fun i => x i + Pi.single 0 t) (aligned x t a) := by
  unfold aligned
  split
  · next h =>
    intro i d
    have he : latticePoint a (sites x a ⌊t / a⌋₊ i) =
        latticePoint a (sample x a i) + Pi.single 0 t := by
      funext j
      by_cases hj : j = 0 <;> simp [latticePoint, sites, step, hj, mul_add, h]
    dsimp only
    rw [he, Pi.add_apply, Pi.add_apply, add_sub_add_right_eq_sub]
    exact nearest x ha i d
  exact nearest _ ha

private theorem aligned_mesh {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    ⌊t / (t / n)⌋₊ = n ∧ t / (n : ℝ) * n = t := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ht.ne', Nat.floor_natCast,
    div_mul_cancel₀ _ hn'.ne']
  exact ⟨rfl, rfl⟩

theorem aligned_limit {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} (h : HasSeparatedLimit ν z ℓ K) (w : PositiveWord) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => depthPair ν (word z ℓ (t / n) w) (word z ℓ (t / n) w) n n)
      atTop (𝓝 (reflectedPairing K (shift w t ht.le) (shift w t ht.le))) := by
  have ha : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun _ hn => div_pos ht (Nat.cast_pos.mpr hn)⟩
  have hs := mirror_separated (shift w t ht.le) (shift w t ht.le)
  have hl := h _ _ _ _ hs
    (Fin.append (fun d => transform (Matrix.diagonal timeSign) (w.polarization d)) w.polarization)
    (fun a => Fin.append (mirror ∘ aligned w.x t a) (aligned w.x t a))
    (fun a => Fin.append (mirror ∘ aligned w.y t a) (aligned w.y t a))
    (fun _ hpos => ⟨nearest_append (mirror_nearest (aligned_nearest w.x t hpos))
      (aligned_nearest w.x t hpos), nearest_append (mirror_nearest (aligned_nearest w.y t hpos))
      (aligned_nearest w.y t hpos)⟩)
  refine (hl.comp ha).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨hf, he⟩ := aligned_mesh ht hn
  simp only [Function.comp_apply, aligned, hf, he, ite_true, word_depth]
  rfl

end Lattice

theorem shift_bound_of_separated {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} (h : HasSeparatedLimit ν z ℓ K) (w : PositiveWord) (t : ℝ) (ht : 0 ≤ t) :
    reflectedPairing K (shift w t ht) (shift w t ht) ≤ reflectedPairing K w w := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst t
    simp
  have ha : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun _ hn => div_pos hpos (Nat.cast_pos.mpr hn)⟩
  refine le_of_tendsto_of_tendsto (Lattice.aligned_limit h w hpos)
    ((pair_limit h w w).comp ha) ?_
  filter_upwards [ha.eventually (Lattice.word_antitone ν z ℓ w)] with n hn
  have he : Lattice.step 0 = 0 := by ext d; simp [Lattice.step]
  simpa only [Lattice.depthPair, he, add_zero, pair, Function.comp_def] using hn (Nat.zero_le n)

end StressTensor.Pointwise
end
