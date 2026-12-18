module

public import StressTensor.Reflection.Site

/-! A positive-time word has an exact lattice representative. For all
sufficiently small positive meshes the whole representative lies on the
open positive side, including all sites in every tensor stencil. -/

@[expose] public section
noncomputable section
namespace StressTensor.Reflection

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open scoped Topology

variable {n : ℕ}

theorem mirror_nearest {a : ℝ} {x : Config 2 n} {p : Fin n → Site}
    (h : IsNearest a x p) : IsNearest a (timeReflectionN 2 x) (mirror ∘ p) := by
  intro i d
  by_cases hd : d = 0
  · subst d
    simpa only [latticePoint, mirror, timeReflectionN, timeReflection, Function.comp_apply,
      ite_true, Int.cast_neg, mul_neg, neg_sub_neg, abs_sub_comm]
      using h i 0
  simpa [latticePoint, mirror, timeReflectionN, timeReflection, hd] using h i d

theorem mirror_ne {x y : Point 2} (hx : 0 < x 0) (hy : 0 < y 0) :
    timeReflection 2 x ≠ y := by
  intro he
  have e := congrFun he 0
  simp only [timeReflection, ite_true] at e
  linarith

theorem mirror_injective : Function.Injective (timeReflection 2) := by
  refine Function.LeftInverse.injective (g := timeReflection 2) ?_
  intro x
  funext i
  by_cases hi : i = 0 <;> simp [timeReflection, hi]

theorem mirror_append_injective {m : ℕ} {x : Config 2 n} {y : Config 2 m}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hp : ∀ i, 0 < x i 0) (hq : ∀ j, 0 < y j 0) :
    Function.Injective (Fin.append (timeReflectionN 2 x) y) :=
  Fin.append_injective_iff.mpr
    ⟨mirror_injective.comp hx, hy, fun i j => mirror_ne (hp i) (hq j)⟩

/-- Coincident sites in two different positive words are allowed. Reflection
strictly separates one whole word from the other. -/
theorem mirror_separated (u v : PositiveWord) :
    IsSeparated (Fin.append (timeReflectionN 2 u.x) v.x)
      (Fin.append (timeReflectionN 2 u.y) v.y) := by
  obtain ⟨ux, uy, hu⟩ := separated_iff.mp u.separated
  obtain ⟨vx, vy, hv⟩ := separated_iff.mp v.separated
  refine separated_iff.mpr ⟨mirror_append_injective ux vx u.stressTime v.stressTime,
    mirror_append_injective uy vy u.magneticTime v.magneticTime, ?_⟩
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right, timeReflectionN]
  · exact mirror_injective.ne (hu _ _)
  · exact mirror_ne (u.stressTime _) (v.magneticTime _)
  · exact Ne.symm (mirror_ne (u.magneticTime _) (v.stressTime _))
  · exact hv _ _

theorem sample_positive {x : Config 2 n} (hp : ∀ i, 0 < x i 0) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i, 1 < sample x a i 0 := by
  refine eventually_all.mpr fun i => ?_
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := tendsto_pi_nhds.mp (sample_tendsto (x := x) (p := sample x)
    (fun _ h => nearest x h) i) 0
  filter_upwards [self_mem_nhdsWithin, ha.eventually_lt ht (hp i)] with a h hlt
  have aux : a * 1 < a * (sample x a i 0 : ℝ) := by
    rw [mul_one]
    exact hlt
  have hpos : 0 < a := h
  exact_mod_cast (lt_of_mul_lt_mul_left aux hpos.le)

/-- The same physical normalizations as in the lattice moment. -/
def word (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (a : ℝ) (w : PositiveWord)
    (σ : SpinConfiguration) : ℝ :=
  (∏ i, contract (w.polarization i) (latticeTensor ℓ σ (sample w.x a i)) / a ^ 3) *
    ∏ j, (z a : ℝ) * spinValue σ (sample w.y a j)

variable (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)

theorem continuous_word (a : ℝ) (w : PositiveWord) : Continuous (word z ℓ a w) := by
  unfold word
  exact (continuous_finsetProd _ fun i _ =>
    (continuous_contract ℓ (sample w.x a i) (w.polarization i)).div_const _).mul
    (continuous_finsetProd _ fun j _ => continuous_const.mul (continuous_spin (sample w.y a j)))

theorem positive_word (w : PositiveWord) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ σ τ, (∀ x : Site, 0 < x 0 → σ x = τ x) →
      word z ℓ a w σ = word z ℓ a w τ := by
  filter_upwards [sample_positive w.stressTime, sample_positive w.magneticTime]
    with a hx hy σ τ h
  unfold word
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [positive_tensor ℓ h _ (hx i)]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [positive_spin h _ (lt_trans zero_lt_one (hy i))]

/-- Mixed pairing of two arbitrary lengths at one lattice spacing. -/
def pair (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (u v : PositiveWord) : ℝ :=
  ∫ σ, word z ℓ a u (σ ∘ mirror) * word z ℓ a v σ ∂ν.val.toMeasure

theorem pair_eq_moment (ν : CriticalState) (a : ℝ) (u v : PositiveWord) :
    pair ν z ℓ a u v =
    latticeMoment ν z ℓ a
      (Fin.append (mirror ∘ sample u.x a) (sample v.x a))
      (Fin.append (mirror ∘ sample u.y a) (sample v.y a))
      (Fin.append (fun i => transform (Matrix.diagonal timeSign) (u.polarization i))
        v.polarization) := by
  unfold pair latticeMoment
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [word, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply, mirror_contract, mirror_spin]
  ring

variable {z ℓ}

/-- Nearest sites for the reflected first word are chosen by reflecting
its samples. The second word uses its own samples. No tie rule is needed. -/
theorem pair_limit {ν : CriticalState} {K : MixedKernel}
    (h : HasSeparatedLimit ν z ℓ K) (u v : PositiveWord) :
    Tendsto (fun a => pair ν z ℓ a u v) (𝓝[>] 0) (𝓝 (reflectedPairing K u v)) := by
  simp only [pair_eq_moment]
  exact h _ _ _ _ (mirror_separated u v) _ _ _ fun _ ha =>
    ⟨nearest_append (mirror_nearest (nearest u.x ha)) (nearest v.x ha),
     nearest_append (mirror_nearest (nearest u.y ha)) (nearest v.y ha)⟩

end StressTensor.Reflection
end
