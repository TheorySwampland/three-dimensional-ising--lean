module

public import StressTensor.Unit.Scale
public import StressTensor.Unit.Drift
import StressTensor.Agreement.Expansion
import Mathlib.Tactic.Ring

/-! Transfer of arbitrary mixed lattice limits to the fixed calibration.
This needs no quantification over moving polarizations and no convergence
rate for the measured units. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {K : MixedKernel}
    {T : StressInsertion} {L : ℝ → ℝ × ℝ} {ℓ : ℝ × ℝ} {k m : ℕ}

private theorem surviving_term (F : (Fin k → Tensor) → ℝ) (A : Fin k → Tensor) :
    (∑ b : Fin k → Bool, (∏ i, if b i then (0 : ℝ) else 1) *
      F (fun i => part (A i) (b i))) = F A := by
  rw [Finset.sum_eq_single (fun _ : Fin k => false)]
  · simp [part]
  · intro b _ h
    have he : ∃ i, b i = true := by
      by_contra! he
      exact h (funext fun i => Bool.eq_false_iff.mpr (he i))
    obtain ⟨i, hi⟩ := he
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])) _
  · simp

/-- Transfer along any family of sites, without separation or motion
assumptions except for the given limits at each fixed polarization. -/
theorem lattice_transfer_ne (hℓ : ℓ.1 ≠ 0 ∧ ℓ.2 ≠ 0) (hL : Tendsto L atTop (𝓝 ℓ))
    {p : ℝ → Fin k → Site} {q : ℝ → Fin m → Site} {F : (Fin k → Tensor) → ℝ}
    (h : ∀ A, Tendsto (fun a => latticeMoment ν z (L a⁻¹) a (p a) (q a) A)
      (𝓝[>] 0) (𝓝 (F A))) (A : Fin k → Tensor) :
    Tendsto (fun a => latticeMoment ν z ℓ a (p a) (q a) A) (𝓝[>] 0) (𝓝 (F A)) := by
  rw [← surviving_term F A]
  have hs (b : Fin k → Bool) := (tendsto_finsetProd Finset.univ fun i _ =>
    weight_tendsto_ne hℓ hL (b i)).mul (h (fun i => part (A i) (b i)))
  refine (tendsto_finsetSum Finset.univ fun b _ => hs b).congr' ?_
  filter_upwards [scale_nonzero hℓ hL] with a ha
  exact (lattice_expansion_ne ν z ha ℓ a (p a) (q a) A).symm

theorem lattice_transfer (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hL : Tendsto L atTop (𝓝 ℓ))
    {p : ℝ → Fin k → Site} {q : ℝ → Fin m → Site} {F : (Fin k → Tensor) → ℝ}
    (h : ∀ A, Tendsto (fun a => latticeMoment ν z (L a⁻¹) a (p a) (q a) A)
      (𝓝[>] 0) (𝓝 (F A))) (A : Fin k → Tensor) :
    Tendsto (fun a => latticeMoment ν z ℓ a (p a) (q a) A) (𝓝[>] 0) (𝓝 (F A)) :=
  lattice_transfer_ne ⟨hℓ.1.ne', hℓ.2.ne'⟩ hL h A

theorem MovingScaleLimit.fixed_ne (h : MovingScaleLimit ν z L K)
    (hℓ : ℓ.1 ≠ 0 ∧ ℓ.2 ≠ 0) (hL : Tendsto L atTop (𝓝 ℓ)) :
    MovingLimit ν z ℓ K := by
  intro k m x y hs A p q hp hq
  exact lattice_transfer_ne hℓ hL (fun B => h k m x y hs B p q hp hq) A

theorem MovingScaleLimit.fixed (h : MovingScaleLimit ν z L K)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hL : Tendsto L atTop (𝓝 ℓ)) :
    MovingLimit ν z ℓ K :=
  h.fixed_ne ⟨hℓ.1.ne', hℓ.2.ne'⟩ hL

/-- The exact one-stress conversion in the lattice moment. -/
theorem lattice_single_ne (ν : CriticalState) (z : ℝ → NormalizationFactor) {r : ℝ × ℝ}
    (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (ℓ : ℝ × ℝ) (a : ℝ)
    (x : Site) (q : Fin m → Site) (A : Tensor) :
    latticeMoment ν z ℓ a ![x] q ![A] =
      weight r ℓ false * latticeMoment ν z r a ![x] q ![A] +
      weight r ℓ true * latticeMoment ν z r a ![x] q ![diag A] := by
  have hi (B : Tensor) : Integrable (fun σ =>
      contract B (latticeTensor r σ x) / a ^ 3 *
      (∏ j, (z a : ℝ) * spinValue σ (q j))) ν.val.toMeasure := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop
  simp only [latticeMoment, Fin.prod_univ_one, Matrix.cons_val_zero]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi A).const_mul _) ((hi (diag A)).const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [contract_rescale_ne hr ℓ]
  simp only [weight, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem lattice_single (ν : CriticalState) (z : ℝ → NormalizationFactor) {r : ℝ × ℝ}
    (hr : 0 < r.1 ∧ 0 < r.2) (ℓ : ℝ × ℝ) (a : ℝ)
    (x : Site) (q : Fin m → Site) (A : Tensor) :
    latticeMoment ν z ℓ a ![x] q ![A] =
      weight r ℓ false * latticeMoment ν z r a ![x] q ![A] +
      weight r ℓ true * latticeMoment ν z r a ![x] q ![diag A] :=
  lattice_single_ne ν z ⟨hr.1.ne', hr.2.ne'⟩ ℓ a x q A

/-- The same two coefficients act on the full window and its diagonal
part. The step-integral representation justifies linearity of the sum over
the entire lattice. -/
theorem smear_conversion_ne (ν : CriticalState) (z : ℝ → NormalizationFactor) {r : ℝ × ℝ}
    (hr : r.1 ≠ 0 ∧ r.2 ≠ 0) (ℓ : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    {H : Point 2 → Tensor} {f : Fin m → RealTest} (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    smearedMoment ν z ℓ a H f =
      weight r ℓ false * smearedMoment ν z r a H f +
      weight r ℓ true * smearedMoment ν z r a (fun x => diag (H x)) f := by
  obtain ⟨hA, eA⟩ := Agreement.integral_step ν z r ha hH hf
  obtain ⟨hD, eD⟩ := Agreement.integral_step ν z r ha (diag_test hH) hf
  rw [← (Agreement.integral_step ν z ℓ ha hH hf).2, ← eA, ← eD,
    ← integral_const_mul, ← integral_const_mul, ← integral_add (hA.const_mul _) (hD.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Agreement.step, Agreement.table, lattice_single_ne ν z hr ℓ]
  ring

theorem smear_conversion (ν : CriticalState) (z : ℝ → NormalizationFactor) {r : ℝ × ℝ}
    (hr : 0 < r.1 ∧ 0 < r.2) (ℓ : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    {H : Point 2 → Tensor} {f : Fin m → RealTest} (hH : IsTensorTest H) (hf : IsCompactFamily f) :
    smearedMoment ν z ℓ a H f =
      weight r ℓ false * smearedMoment ν z r a H f +
      weight r ℓ true * smearedMoment ν z r a (fun x => diag (H x)) f :=
  smear_conversion_ne ν z ⟨hr.1.ne', hr.2.ne'⟩ ℓ ha hH hf

theorem SmearedScaleLimit.fixed_ne (h : SmearedScaleLimit ν z L T)
    (hℓ : ℓ.1 ≠ 0 ∧ ℓ.2 ≠ 0) (hL : Tendsto L atTop (𝓝 ℓ)) :
    HasSmearedLimit ν z ℓ T := by
  intro m f hf H hH
  have ht := ((weight_tendsto_ne hℓ hL false).mul (h m f hf H hH)).add
    ((weight_tendsto_ne hℓ hL true).mul (h m f hf _ (diag_test hH)))
  simp only [Bool.false_eq_true, ite_false, ite_true, zero_mul, one_mul, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [scale_nonzero hℓ hL, self_mem_nhdsWithin] with a hr ha
  exact (smear_conversion_ne ν z hr ℓ ha hH hf).symm

theorem SmearedScaleLimit.fixed (h : SmearedScaleLimit ν z L T)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hL : Tendsto L atTop (𝓝 ℓ)) :
    HasSmearedLimit ν z ℓ T :=
  h.fixed_ne ⟨hℓ.1.ne', hℓ.2.ne'⟩ hL

/-- The two scalar calibrations determine both limiting operations for
the same inserted field. Nothing here changes its Ward or contact terms. -/
theorem transfer_both {cD cF : ℝ → ℝ} {τD τF : ℝ}
    (hd : Fixed cD (fun R => (L R).1) τD ℓ.1)
    (hf : Fixed cF (fun R => (L R).2) τF ℓ.2)
    (hp : MovingScaleLimit ν z L T.kernel) (hw : SmearedScaleLimit ν z L T) :
    (0 < ℓ.1 ∧ 0 < ℓ.2) ∧ MovingLimit ν z ℓ T.kernel ∧ HasSmearedLimit ν z ℓ T := by
  have hℓ := And.intro hd.positive hf.positive
  have hL : Tendsto L atTop (𝓝 ℓ) := hd.scale.prodMk_nhds hf.scale
  exact ⟨hℓ, hp.fixed hℓ hL, hw.fixed hℓ hL⟩

end StressTensor.Unit
end
