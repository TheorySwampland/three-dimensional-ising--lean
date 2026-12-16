module

public import UniqueCFT.Observation.MaskInput

/-! Orthogonal multiplication by a measurable mask on real L². The pair
switch keeps the visible data in one channel and the unused data in
the other, giving an isometry without discarding any coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S T : Set X}

/-- Linear projection onto the visible region. -/
def maskProjection (μ : Measure X) (hS : MeasurableSet S) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun f := ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (f + g)).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp g).indicator hS.nullMeasurableSet).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp _)
        (((Lp.memLp g).indicator hS.nullMeasurableSet).toLp _)] with x h h₁ h₂ h₃ h₄
    rw [h, h₄, Pi.add_apply, h₁, h₂]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h₃, Pi.add_apply]
    · simp [hx]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (c • f)).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp _)]
      with x h h₁ h₂ h₃
    rw [RingHom.id_apply, h, h₃, Pi.smul_apply, h₁]
    by_cases hx : x ∈ S <;> simp [hx, h₂]

theorem maskProjection_apply (hS : MeasurableSet S) (f : Lp ℝ 2 μ) :
    ⇑(maskProjection μ hS f) =ᵐ[μ] S.indicator f :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp

theorem maskProjection_inter (hS : MeasurableSet S) (hT : MeasurableSet T) (f : Lp ℝ 2 μ) :
    maskProjection μ hS (maskProjection μ hT f) = maskProjection μ (hS.inter hT) f := by
  apply Lp.ext
  filter_upwards [maskProjection_apply hS (maskProjection μ hT f), maskProjection_apply hT f,
    maskProjection_apply (hS.inter hT) f] with x h h₁ h₂
  by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [h, h₁, h₂, hs, ht]

theorem maskProjection_congr (hS : MeasurableSet S) (hT : MeasurableSet T)
    (he : ∀ᵐ x ∂μ, x ∈ S ↔ x ∈ T) (f : Lp ℝ 2 μ) :
    maskProjection μ hS f = maskProjection μ hT f := by
  apply Lp.ext
  filter_upwards [he, maskProjection_apply hS f, maskProjection_apply hT f] with x hx hs ht
  by_cases h : x ∈ S
  · simp [hs, ht, h, hx.mp h]
  · simp [hs, ht, h, mt hx.mpr h]

theorem maskProjection_univ (f : Lp ℝ 2 μ) :
    maskProjection μ MeasurableSet.univ f = f := by
  apply Lp.ext
  simpa using maskProjection_apply MeasurableSet.univ f

theorem switchInput_projection (hS : MeasurableSet S) (f g : Lp ℝ 2 μ) :
    switchInput S f g = maskProjection μ hS f + (g - maskProjection μ hS g) := by
  apply Lp.ext
  filter_upwards [switchInput_apply hS f g, maskProjection_apply hS f, maskProjection_apply hS g,
    Lp.coeFn_add (maskProjection μ hS f) (g - maskProjection μ hS g),
    Lp.coeFn_sub g (maskProjection μ hS g)] with x h hf hg ha hs
  rw [ha, Pi.add_apply, hs, Pi.sub_apply, hf, hg]
  by_cases hx : x ∈ S
  · simp [h.1 hx, hx]
  · simp [h.2 hx, hx]

theorem switchInput_twice (hS : MeasurableSet S) (f g : Lp ℝ 2 μ) :
    switchInput S (switchInput S f g) (switchInput S g f) = f := by
  apply Lp.ext
  filter_upwards [switchInput_apply hS (switchInput S f g) (switchInput S g f),
    switchInput_apply hS f g, switchInput_apply hS g f] with x h hf hg
  by_cases hx : x ∈ S
  · exact (h.1 hx).trans (hf.1 hx)
  · exact (h.2 hx).trans (hg.2 hx)

theorem switchInput_norm_sq (hS : MeasurableSet S) (f g : Lp ℝ 2 μ) :
    ‖switchInput S f g‖ ^ 2 + ‖switchInput S g f‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := by
  have hs (x : Lp ℝ 2 μ) : ‖x‖ ^ 2 = ∫ y, x y ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [Real.inner_apply, sq]
  simp_rw [hs]
  rw [← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq,
    ← integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq]
  apply integral_congr_ae
  filter_upwards [switchInput_apply hS f g, switchInput_apply hS g f] with x hf hg
  by_cases hx : x ∈ S
  · rw [hf.1 hx, hg.1 hx]
  · rw [hf.2 hx, hg.2 hx, add_comm]

end UniqueCFT.Observation
end
