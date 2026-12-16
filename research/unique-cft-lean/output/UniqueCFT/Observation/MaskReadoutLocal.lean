module

public import UniqueCFT.Observation.MaskReadout
public import UniqueCFT.Observation.MaskSpaceLocal
public import UniqueCFT.Observation.FiniteDifference.Mask

/-! Compatibility of a local report with a larger observation. Only the
embedding of the local signals has to agree with extension by zero.
Neither orthogonality nor disjointness of different windows is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {D S : Set X}

/-- Pairing an extended signal with global data integrates just over
the local window. -/
theorem inner_extendSignal (hD : MeasurableSet D) (u : Lp ℝ 2 (μ.restrict D)) (v : Lp ℝ 2 μ) :
    ⟪extendSignal μ hD u, v⟫ = ∫ x in D, ⟪u x, v x⟫ ∂μ := by
  rw [L2.inner_def, ← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [extendSignal_ae hD u] with x hx
  rw [hx]
  by_cases hd : x ∈ D <;> simp [hd]

variable {V : Submodule ℝ (Lp ℝ 2 (μ.restrict D))} {W : Submodule ℝ (Lp ℝ 2 μ)}
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hD : MeasurableSet D) (U : V →ₗᵢ[ℝ] W)
    (hU : ∀ f, (U f).val = extendSignal μ hD f.val)

include hU

/-- When the physical signal restricts to one in the local space, the
orthogonal readout is exactly that signal. -/
theorem readProjection_of_restrict {x : V} {y : W} (he : ⇑y.val =ᵐ[μ.restrict D] ⇑x.val) :
    readProjection U y = x := by
  apply ext_inner_left ℝ
  intro f
  rw [readProjection_inner_right, Submodule.coe_inner, hU, inner_extendSignal,
    Submodule.coe_inner, L2.inner_def]
  exact integral_congr_ae (he.mono fun _ h => by simp only [h])

/-- A local readout is unchanged when all data outside its window are
replaced. This gives exact locality for every realization of the noises. -/
theorem readProjection_select_window (k : StableMask W D) (y z : W) :
    readProjection U (k.select y z) = readProjection U y := by
  apply ext_inner_left ℝ
  intro f
  rw [readProjection_inner_right, readProjection_inner_right]
  apply k.inner_select
  rw [hU]
  filter_upwards [extendSignal_ae hD f.val] with x hx
  intro hd
  rw [hx, Set.indicator_of_notMem hd]

/-- Projecting each of the two noises and switching locally is exactly
the projected full observation. -/
theorem readProjection_select_of_extend (h : StableMask V S) (k : StableMask W S) (y z : W) :
    readProjection U (k.select y z) = h.select (readProjection U y) (readProjection U z) := by
  apply h.readProjection_select k
  intro f g
  apply Subtype.ext
  rw [hU, k.select_coe, hU, hU, h.select_coe]
  exact extendSignal_switch hD h.measurable _ _

/-- The projected masked observation is built from the restricted signal
and the two projected noises on the original coupling. -/
theorem readProjection_report (h : StableMask V S) (k : StableMask W S)
    {x : V} {y : W} (he : ⇑y.val =ᵐ[μ.restrict D] ⇑x.val) (w w' : W) :
    readProjection U (k.select (y + w) w') =
      h.select (x + readProjection U w) (readProjection U w') := by
  rw [readProjection_select_of_extend hD U hU h k, map_add, readProjection_of_restrict hD U hU he]

end UniqueCFT.Observation
end
