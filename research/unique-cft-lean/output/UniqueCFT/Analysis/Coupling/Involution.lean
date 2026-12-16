module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Lift a symmetry of a family of observations to a symmetry of
the original probability space. The observations need only determine
the sample almost surely. Their index set can be uncountable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open MeasureTheory Filter Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X]
    {μ : Measure X} {r : X → Y} {d : Y → X} {s : Y → Y}

private theorem exact_involution {f : X → X} (hf : Measurable f)
    (hi : ∀ᵐ x ∂μ, f (f x) = x) :
    ∃ u : X ≃ᵐ X, u.symm = u ∧ u =ᵐ[μ] f := by
  classical
  let E := {x | f (f x) = x}
  let g := E.piecewise f id
  have hm : Measurable g :=
    hf.piecewise (measurableSet_eq_fun (hf.comp hf) measurable_id) measurable_id
  have hg : Function.Involutive g := by
    intro x
    by_cases hx : x ∈ E
    · have hy : f x ∈ E := congrArg f (show f (f x) = x from hx)
      rw [show g x = f x from piecewise_eq_of_mem _ _ _ hx,
        show g (f x) = f (f x) from piecewise_eq_of_mem _ _ _ hy]
      exact hx
    have he : g x = x := piecewise_eq_of_notMem _ _ _ hx
    exact (congrArg g he).trans he
  exact ⟨MeasurableEquiv.ofInvolutive g hg hm,rfl,
    hi.mono fun _ hx => piecewise_eq_of_mem _ _ _ (show _ ∈ E from hx)⟩

/-- A measurable scalar observation after transport agrees almost
everywhere with the transformed observation. No intersection over
all measurable functions is taken. -/
theorem lift_involution (hr : Measurable r) (hd : Measurable d) (hs : Measurable s)
    (he : ∀ᵐ x ∂μ, d (r x) = x) (hi : Function.Involutive s)
    (hl : μ.map (s ∘ r) = μ.map r) :
    ∃ u : X ≃ᵐ X, u.symm = u ∧ MeasurePreserving u μ μ ∧
      ∀ a : Y → ℝ, Measurable a → ∀ᵐ x ∂μ, a (r (u x)) = a (s (r x)) := by
  let f := d ∘ s ∘ r
  have hf : Measurable f := hd.comp (hs.comp hr)
  have hp : μ.map f = μ := by
    rw [show f = d ∘ (s ∘ r) from rfl,← Measure.map_map hd (hs.comp hr),hl,
      Measure.map_map hd hr,Measure.map_congr (show d ∘ r =ᵐ[μ] id from he),Measure.map_id]
  have ht : ∀ᵐ y ∂μ.map (s ∘ r), f (d y) = d (s y) := by
    rw [hl]
    apply (ae_map_iff hr.aemeasurable (measurableSet_eq_fun (hf.comp hd) (hd.comp hs))).mpr
    exact he.mono fun x hx => congrArg f hx
  have hff : ∀ᵐ x ∂μ, f (f x) = x := by
    filter_upwards [ae_of_ae_map (hs.comp hr).aemeasurable ht,he] with x hx hx'
    exact hx.trans ((congrArg d (hi (r x))).trans hx')
  obtain ⟨u,hu,heq⟩ := exact_involution hf hff
  refine ⟨u,hu,⟨u.measurable,(Measure.map_congr heq).trans hp⟩,fun a ha => ?_⟩
  have h : ∀ᵐ y ∂μ.map (s ∘ r), a (r (d y)) = a y := by
    rw [hl]
    apply (ae_map_iff hr.aemeasurable (measurableSet_eq_fun (ha.comp (hr.comp hd)) ha)).mpr
    exact he.mono fun x hx => congrArg (a ∘ r) hx
  filter_upwards [heq,ae_of_ae_map (hs.comp hr).aemeasurable h] with x hx hy
  rw [hx]
  exact hy

end UniqueCFT.Coupling
end
