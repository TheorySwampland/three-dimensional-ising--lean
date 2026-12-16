module

public import UniqueCFT.Entropy.WordDouble

/-!
# Strong-star approximation on a fixed vector

The graph of `a ↦ (aΩ, a*Ω)` is a real subspace. Its annihilating
functionals can be tested on the two-vector orbit, where the action of
the algebra is complex-linear. This passes from double-commutant density
to the simultaneous approximation needed by the variational integral.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StarSubalgebra ℂ (H →L[ℂ] H)} {z : H →L[ℂ] H}

def graph (Ω : H) (a : H →L[ℂ] H) : Space H := pair (a Ω) ((star a) Ω)

def graphs (S : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) : Submodule ℝ (Space H) where
  carrier := {x | ∃ a ∈ S, graph Ω a = x}
  zero_mem' := by
    refine ⟨0, zero_mem _, ?_⟩
    rw [graph, star_zero]
    rfl
  add_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a+b, add_mem ha hb, ?_⟩
    rw [graph, star_add]
    rfl
  smul_mem' := by
    rintro r x ⟨a, ha, rfl⟩
    refine ⟨(r : ℂ) • a, S.smul_mem ha _, ?_⟩
    rw [graph, star_smul]
    simp [graph, pair]
    rfl

local instance : InnerProductSpace ℝ (Space H) := InnerProductSpace.rclikeToReal ℂ _

theorem graph_inner (Ω : H) (a : H →L[ℂ] H) (x y : H) :
    inner ℝ (graph Ω a) (pair x y) =
      inner ℝ (diag a (pair Ω y)) (pair x Ω) := by
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change (inner ℂ (a Ω) x + inner ℂ ((star a) Ω) y).re =
    (inner ℂ (a Ω) x + inner ℂ (a y) Ω).re
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    Complex.add_re, Complex.add_re]
  exact congrArg (fun r => (inner ℂ (a Ω) x).re + r) (inner_re_symm (𝕜 := ℂ) Ω (a y))

theorem graph_closed (hz : z ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer) (Ω : H) :
    graph Ω z ∈ (graphs S Ω).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  rintro ⟨⟨x, y⟩⟩ hv
  change inner ℝ (graph Ω z) (pair x y) = 0
  rw [graph_inner]
  let T := (orbitMap S (pair Ω y)).range
  let Z := {v : Space H | inner ℝ v (pair x Ω) = 0}
  have hc : IsClosed Z := isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have ht : (T : Set (Space H)) ⊆ Z := by
    rintro v ⟨a, rfl⟩
    change inner ℝ (diag a.val (pair Ω y)) (pair x Ω) = 0
    rw [← graph_inner]
    exact (Submodule.mem_orthogonal _ _).mp hv _ ⟨a.val, a.property, rfl⟩
  exact closure_minimal ht hc (orbit_closed hz (pair Ω y))

/-- Approximate both vectors of the graph to any prescribed tolerance. -/
theorem exists_graph (hz : z ∈ (S : Set (H →L[ℂ] H)).centralizer.centralizer) (Ω : H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ S, dist (graph Ω z) (graph Ω a) < ε := by
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := Metric.mem_closure_iff.mp
    (show graph Ω z ∈ closure ((graphs S Ω : Submodule ℝ (Space H)) : Set (Space H)) from
      graph_closed hz Ω) ε hε
  exact ⟨a, ha, he⟩

end UniqueCFT.Entropy.PulseWord.Algebra.Double
end
