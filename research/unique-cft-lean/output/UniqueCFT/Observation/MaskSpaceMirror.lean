module

public import UniqueCFT.Observation.MaskGaussian

/-! Include one reflected copy of every signal before projecting to masks.
The resulting finite-dimensional space admits an exact mirror involution,
and a pair of independent Gaussian arrays can be reflected together. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

variable {X I J : Type*} [MeasurableSpace X] {μ : Measure X} {r : X → X}

/-- A volume-preserving involution acts on the chosen report space. -/
structure StableMirror (V : Submodule ℝ (Lp ℝ 2 μ)) (r : X → X) : Prop where
  preserving : MeasurePreserving r μ μ
  involutive : Function.Involutive r
  closed : ∀ f ∈ V, Lp.compMeasurePreserving r preserving f ∈ V

namespace StableMirror

variable {V : Submodule ℝ (Lp ℝ 2 μ)} (h : StableMirror V r)

/-- Reflection on the finite signal space, expressed as a pullback. -/
def action : V →ₗᵢ[ℝ] V where
  toLinearMap := (Lp.compMeasurePreservingₗ ℝ r h.preserving).restrict h.closed
  norm_map' f := Lp.norm_compMeasurePreserving f.val h.preserving

theorem action_coe (f : V) : (h.action f).val = Lp.compMeasurePreserving r h.preserving f.val := rfl

theorem action_twice : Function.Involutive h.action := by
  intro f
  apply Subtype.ext
  rw [h.action_coe, h.action_coe, ← Lp.compMeasurePreserving_comp_apply]
  have he : r ∘ r = id := funext h.involutive
  simpa only [he] using Lp.compMeasurePreserving_id_apply f.val

def isometry : V ≃ₗᵢ[ℝ] V where
  toFun := h.action
  invFun := h.action
  left_inv := h.action_twice
  right_inv := h.action_twice
  map_add' := map_add h.action
  map_smul' := map_smul h.action
  norm_map' := h.action.norm_map

theorem action_select {S T : Set X} (hS : StableMask V S) (hT : StableMask V T)
    (he : ∀ᵐ x ∂μ, r x ∈ T ↔ x ∈ S) (f g : V) :
    hT.select (h.action f) (h.action g) = h.action (hS.select f g) := by
  apply Subtype.ext
  apply switchInput_comp hS.measurable hT.measurable h.preserving
  filter_upwards [h.preserving.quasiMeasurePreserving.ae he] with x hx
  rw [h.involutive] at hx
  exact hx.symm

variable [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Orthogonal reflection preserves standard Gaussian noise. -/
theorem measurePreserving : MeasurePreserving h.action (stdGaussian V) (stdGaussian V) :=
  ⟨h.action.continuous.measurable, stdGaussian_map h.isometry⟩

/-- Act on both independent observations with the same mirror. -/
def pair : (V × V) ≃ᵐ (V × V) :=
  MeasurableEquiv.prodCongr h.isometry.toHomeomorph.toMeasurableEquiv
    h.isometry.toHomeomorph.toMeasurableEquiv

theorem measurePreserving_pair :
    MeasurePreserving h.pair ((stdGaussian V).prod (stdGaussian V))
      ((stdGaussian V).prod (stdGaussian V)) :=
  h.measurePreserving.prod h.measurePreserving

end StableMirror

namespace SpatialFamily

variable (F : SpatialFamily μ I) (hr : MeasurePreserving r μ μ)

/-- Add a reflected copy of every profile. -/
def mirrored : SpatialFamily μ (Bool × I) where
  profile k := if k.1 then F.profile k.2 ∘ r else F.profile k.2
  mem k := by
    split
    · exact (F.mem _).comp_measurePreserving hr
    · exact F.mem _

theorem mirrored_profile (hinv : Function.Involutive r) (b : Bool) (i : I) (x : X) :
    (F.mirrored hr).profile (b, i) (r x) = (F.mirrored hr).profile (!b, i) x := by
  cases b <;> simp [mirrored, hinv x]

variable (S : J → Set X) (hS : ∀ j, MeasurableSet (S j))

/-- Pullback of a masked profile is another profile in the enlarged
space. Equality on the mask boundaries is not required. -/
theorem mirrored_masked_stable (hinv : Function.Involutive r)
    (he : ∀ j, ∃ k, ∀ᵐ x ∂μ, r x ∈ S k ↔ x ∈ S j) :
    StableMirror ((F.mirrored hr).masked S hS).span r := by
  let G := (F.mirrored hr).masked S hS
  refine ⟨hr, hinv, G.map_span (Lp.compMeasurePreservingₗ ℝ r hr) ?_⟩
  have hmap (i j : Option J × Bool × I)
      (h : G.profile i ∘ r =ᵐ[μ] G.profile j) :
      Lp.compMeasurePreserving r hr (G.vector i).val = (G.vector j).val := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving _ hr).trans
      ((hr.quasiMeasurePreserving.ae_eq_comp (G.vector_ae i)).trans
        (h.trans (G.vector_ae j).symm))
  rintro ⟨_ | j, b, i⟩
  · exact ⟨(none, !b, i), hmap _ _ (.of_forall fun x => F.mirrored_profile hr hinv b i x)⟩
  · obtain ⟨k, hk⟩ := he j
    refine ⟨(some k, !b, i), hmap _ _ ?_⟩
    filter_upwards [hr.quasiMeasurePreserving.ae hk] with x hx
    rw [hinv] at hx
    change (S j).indicator ((F.mirrored hr).profile (b, i)) (r x) =
      (S k).indicator ((F.mirrored hr).profile (!b, i)) x
    by_cases hj : r x ∈ S j
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem (hx.mpr hj), F.mirrored_profile hr hinv]
    · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem (mt hx.mp hj)]

end SpatialFamily

end UniqueCFT.Observation
end
