module

public import UniqueCFT.Observation.MaskProjection
public import UniqueCFT.Observation.SpatialFamily

/-! Enlarge a finite family of signal profiles by the actually used
deterministic masks. Closure under intersections makes the resulting
finite-dimensional report space stable under every such switch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {X I J : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A report subspace contains both pieces of every one of its inputs. -/
structure StableMask (V : Submodule ℝ (Lp ℝ 2 μ)) (S : Set X) : Prop where
  measurable : MeasurableSet S
  project : ∀ f ∈ V, maskProjection μ measurable f ∈ V

namespace StableMask

variable {V : Submodule ℝ (Lp ℝ 2 μ)} {S : Set X} (h : StableMask V S)

/-- Select the first observation on the visible region, the second
outside it, staying in the chosen observation space. -/
def select (f g : V) : V :=
  ⟨switchInput S f.val g.val, by
    rw [switchInput_projection h.measurable]
    exact V.add_mem (h.project _ f.property) (V.sub_mem g.property (h.project _ g.property))⟩

theorem select_coe (f g : V) : (h.select f g).val = switchInput S f.val g.val := rfl

theorem select_twice (f g : V) : h.select (h.select f g) (h.select g f) = f :=
  Subtype.ext (switchInput_twice h.measurable _ _)

theorem select_norm_sq (f g : V) :
    ‖h.select f g‖ ^ 2 + ‖h.select g f‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 :=
  switchInput_norm_sq h.measurable _ _

theorem select_add (f f' g g' : V) :
    h.select (f + f') (g + g') = h.select f g + h.select f' g' := by
  apply Subtype.ext
  simp only [select_coe, Submodule.coe_add, switchInput_projection h.measurable, map_add]
  abel

theorem select_smul (c : ℝ) (f g : V) : h.select (c • f) (c • g) = c • h.select f g := by
  apply Subtype.ext
  simp only [select_coe, Submodule.coe_smul_of_tower, switchInput_projection h.measurable,
    map_smul, smul_add, smul_sub]

theorem select_signal (f g v : V) :
    h.select (f + v) g = h.select f g + h.select v 0 := by
  simpa using h.select_add f v g 0

end StableMask

namespace SpatialFamily

variable (F : SpatialFamily μ I)

/-- Invariance on the original profiles extends to their entire span. -/
theorem map_span (A : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ)
    (h : ∀ i, ∃ j, A (F.vector i).val = (F.vector j).val) :
    ∀ f ∈ F.span, A f ∈ F.span := by
  have he : F.span ≤ Submodule.comap A F.span := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h i
    exact (Submodule.mem_comap.mpr (hj.symm ▸ (F.vector j).property))
  exact fun _ hf => he hf

variable (S : J → Set X) (hS : ∀ j, MeasurableSet (S j))

/-- Keep all original vectors and one projection of each vector for
every mask. This construction does not require linear independence. -/
def masked : SpatialFamily μ (Option J × I) where
  profile k := match k.1 with
    | none => F.profile k.2
    | some j => (S j).indicator (F.profile k.2)
  mem k := by
    rcases k with ⟨_ | j, i⟩
    · exact F.mem i
    · exact (F.mem i).indicator (hS j).nullMeasurableSet

theorem span_le_masked : F.span ≤ (F.masked S hS).span := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ((F.masked S hS).vector (none, i)).property

/-- Isometric embedding of the unmasked report space. -/
def maskEmbedding : F.span →ₗᵢ[ℝ] (F.masked S hS).span where
  toLinearMap := Submodule.inclusion (F.span_le_masked S hS)
  norm_map' _ := rfl

theorem maskEmbedding_vector (i : I) :
    F.maskEmbedding S hS (F.vector i) = (F.masked S hS).vector (none, i) := rfl

theorem maskEmbedding_ae (i : I) :
    ((F.masked S hS).span.subtypeₗᵢ (F.maskEmbedding S hS (F.vector i)) : X → ℝ) =ᵐ[μ]
      F.profile i := F.vector_ae i

/-- Projecting any original signal gives its labeled masked vector. -/
theorem maskProjection_vector (j : J) (i : I) :
    maskProjection μ (hS j) (F.vector i).val = ((F.masked S hS).vector (some j, i)).val := by
  apply Lp.ext
  filter_upwards [maskProjection_apply (hS j) (F.vector i).val,
    F.vector_ae i, (F.masked S hS).vector_ae (some j, i)] with x hx hu hv
  change (F.vector i).val x = F.profile i x at hu
  change ((F.masked S hS).vector (some j, i)).val x = (S j).indicator (F.profile i) x at hv
  rw [hx, hv]
  by_cases hm : x ∈ S j <;> simp [hm, hu]

/-- The enlargement is stable for all masks at once. -/
theorem masked_stable (hinter : ∀ i j, ∃ k, S i ∩ S j = S k) (j : J) :
    StableMask (F.masked S hS).span (S j) := by
  refine ⟨hS j, (F.masked S hS).map_span _ ?_⟩
  rintro ⟨_ | k, i⟩
  · exact ⟨(some j, i), F.maskProjection_vector S hS j i⟩
  · obtain ⟨m, hm⟩ := hinter j k
    refine ⟨(some m, i), ?_⟩
    rw [← F.maskProjection_vector, ← F.maskProjection_vector, maskProjection_inter]
    exact maskProjection_congr _ _ (.of_forall fun _ => by rw [hm]) _

end SpatialFamily

end UniqueCFT.Observation
end
