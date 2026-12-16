module

public import UniqueCFT.Field.GNS.Time
import UniqueCFT.Conformal.Domain.WordTensor

/-! Moment-preserving one-parameter motions of real tests. The Hilbert
group law and unitarity come from the dense cyclic algebra. One-sided
continuity of individual test orbits suffices for strong continuity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.WightmanAxiom Filter
open scoped Topology InnerProductSpace

variable {d : ℕ} [NeZero d] {R : WightmanFamily d}

/-- An additive action on test letters preserving all vacuum moments. -/
structure WordFlow (R : WightmanFamily d) where
  test : ℝ → GNS.Letter d → GNS.Letter d
  zero : test 0 = id
  add : ∀ s t, test (s+t) = test s ∘ test t
  preserves : ∀ t, (GNS.family R).Preserves (test t)

namespace WordFlow

variable (g : WordFlow R)

def action (t : ℝ) : GNS.space R →L[ℂ] GNS.space R :=
  (g.preserves t).action.toContinuousLinearMap

theorem action_vector (t : ℝ) (u : List (GNS.Letter d)) :
    g.action t (GNS.vector R u) = GNS.vector R (u.map (g.test t)) :=
  (g.preserves t).action_vector u

theorem action_zero : g.action 0 = 1 := by
  apply GNS.Family.ext_on_vectors
  intro u
  change g.action 0 (GNS.vector R u) = GNS.vector R u
  rw [action_vector, g.zero, List.map_id]

theorem action_add (s t : ℝ) : g.action (s+t) = (g.action s).comp (g.action t) := by
  apply GNS.Family.ext_on_vectors
  intro u
  change g.action (s+t) (GNS.vector R u) = g.action s (g.action t (GNS.vector R u))
  rw [action_vector, action_vector, action_vector, List.map_map, g.add]

theorem norm_action (t : ℝ) (x : GNS.space R) :
    ‖g.action t x‖ = ‖x‖ := (g.preserves t).action.norm_map x

theorem inner_action (t : ℝ) (x y : GNS.space R) :
    ⟪g.action t x, g.action t y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (g.preserves t).action.inner_map_map x y

theorem action_adjoint (t : ℝ) : (g.action t).adjoint = g.action (-t) := by
  ext x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, ← g.inner_action t (g.action (-t) x) y,
    ← ContinuousLinearMap.comp_apply, ← g.action_add, add_neg_cancel, g.action_zero]
  rfl

/-- A left limit of test transformations in Schwartz topology. -/
def LeftContinuous : Prop :=
  ∀ f, Tendsto (fun t => g.test t f) (𝓝[≤] 0) (𝓝 f)

theorem vector_left (h : g.LeftContinuous) (u : List (GNS.Letter d)) :
    Tendsto (fun t => g.action t (GNS.vector R u)) (𝓝[≤] 0) (𝓝 (GNS.vector R u)) := by
  have ht : Tendsto (fun t => g.test t ∘ u.get) (𝓝[≤] 0) (𝓝 u.get) :=
    tendsto_pi_nhds.mpr fun i => h (u.get i)
  have hv := (GNS.continuous_vector_ofFn R).continuousAt.tendsto.comp ht
  rw [List.ofFn_get] at hv
  refine hv.congr fun t => ?_
  rw [Function.comp_apply, action_vector, ← List.map_ofFn, List.ofFn_get]

theorem continuousAt_zero (h : g.LeftContinuous) (u : List (GNS.Letter d)) :
    ContinuousAt (fun t => g.action t (GNS.vector R u)) 0 := by
  have ht : Tendsto (fun t : ℝ => -|t|) (𝓝 0) (𝓝[≤] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun t => neg_nonpos.mpr (abs_nonneg t)⟩
    simpa using! (continuous_id.abs.neg.tendsto (0 : ℝ))
  have hv := (g.vector_left h u).comp ht
  rw [ContinuousAt, g.action_zero, one_apply_eq_self, tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hv
  refine hv.congr fun t => ?_
  rw [Function.comp_apply]
  rcases le_total t 0 with ht' | ht'
  · rw [abs_of_nonpos ht', neg_neg]
  · rw [abs_of_nonneg ht', ← g.norm_action t, map_sub, ← ContinuousLinearMap.comp_apply,
      ← g.action_add, add_neg_cancel, g.action_zero, one_apply_eq_self, norm_sub_rev]

theorem continuous (h : g.LeftContinuous) (ξ : GNS.space R) :
    Continuous fun t => g.action t ξ := by
  refine GNS.Family.continuous_of_vectors (m := GNS.family R) (fun t => (g.preserves t).action)
    (fun u => ?_) ξ
  change Continuous (fun t => g.action t (GNS.vector R u))
  apply continuous_iff_continuousAt.mpr
  intro s
  have ht : Tendsto (fun t => t - s) (𝓝 s) (𝓝 0) := by
    exact (continuous_id.sub continuous_const).tendsto' s (0 : ℝ) (sub_self s)
  have hv := ((g.action s).continuous.tendsto _).comp ((g.continuousAt_zero h u).tendsto.comp ht)
  simpa only [ContinuousAt, Function.comp_def, ← ContinuousLinearMap.comp_apply, ← g.action_add,
    add_sub_cancel, add_zero] using hv

/-- The unitary group in the OS operator interface. -/
def group (h : g.LeftContinuous) : OneParameterUnitaryGroup (GNS.space R) where
  U := g.action
  unitary_left t := by rw [g.action_adjoint, ← g.action_add, neg_add_cancel, g.action_zero]
  unitary_right t := by rw [g.action_adjoint, ← g.action_add, add_neg_cancel, g.action_zero]
  zero := g.action_zero
  add := g.action_add
  continuous := g.continuous h

end WordFlow
end UniqueCFT.Diamond
end
