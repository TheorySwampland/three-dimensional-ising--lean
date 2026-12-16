module

public import UniqueCFT.Field.GNS.Space
public import Mathlib.Analysis.Normed.Operator.Extend

/-! A moment-preserving transformation of letters acts isometrically on
the completed cyclic space. Continuity and equalities of bounded maps
can be checked just on the original word vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Family

open UniformSpace Filter
open scoped Topology InnerProductSpace

variable {X : Type*} (m : Family X)

/-- Relabeling preserves every vacuum word, including its length. -/
def Preserves (σ : X → X) : Prop := ∀ u, m.moment (u.map σ) = m.moment u

private def relabel (σ : X → X) : (List X →₀ ℂ) →ₗ[ℂ] (List X →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (List.map σ)

private theorem relabel_single (σ : X → X) (u : List X) (c : ℂ) :
    relabel σ (.single u c) = .single (u.map σ) c := Finsupp.mapDomain_single

variable {m} {σ : X → X}

private theorem Preserves.inner (h : m.Preserves σ) (f g : List X →₀ ℂ) :
    ⟪m.lift (relabel σ f), m.lift (relabel σ g)⟫_ℂ = ⟪m.lift f, m.lift g⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, inner_add_left, hf, hg]
  | single u c =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, inner_add_right, hf, hg]
    | single v d =>
      simp only [relabel_single, m.lift_single, inner_smul_left, inner_smul_right, m.inner_vector,
        ← List.map_reverse, ← List.map_append, h _]

/-- Isometry on polynomials, using the seminorm induced by the moments. -/
def Preserves.polynomialAction (h : m.Preserves σ) : m.Polynomial →ₗᵢ[ℂ] m.Polynomial where
  toLinearMap := m.wrap.toLinearMap.comp ((Finsupp.lmapDomain ℂ ℂ (List.map σ)).comp
    m.wrap.symm.toLinearMap)
  norm_map' p := by
    obtain ⟨f, rfl⟩ := m.wrap.surjective p
    have hn : ‖m.lift (relabel σ f)‖ = ‖m.lift f‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h.inner, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    change ‖(m.wrap (relabel σ f) : Completion m.Polynomial)‖ =
      ‖(m.wrap f : Completion m.Polynomial)‖ at hn
    rw [Completion.norm_coe, Completion.norm_coe] at hn
    exact hn

/-- The induced Hilbert space isometry. -/
def Preserves.action (h : m.Preserves σ) : m.Space →ₗᵢ[ℂ] m.Space :=
  (Completion.toComplₗᵢ.comp h.polynomialAction).fromCompletion

theorem Preserves.action_vector (h : m.Preserves σ) (u : List X) :
    h.action (m.vector u) = m.vector (u.map σ) := by
  change (Completion.toComplₗᵢ.comp h.polynomialAction).fromCompletion
    (m.wrap (.single u 1) : Completion m.Polynomial) = _
  rw [LinearIsometry.fromCompletion_apply_coe]
  change m.lift (relabel σ (.single u 1)) = _
  rw [relabel_single]
  rfl

/-- Bounded operators agreeing on all words agree on the Hilbert space. -/
theorem ext_on_vectors {A B : m.Space →L[ℂ] m.Space} (h : ∀ u, A (m.vector u) = B (m.vector u)) :
    A = B := by
  apply DFunLike.coe_injective
  apply m.dense_lift.equalizer A.continuous B.continuous
  funext f
  change A (m.lift f) = B (m.lift f)
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single u c => simp only [m.lift_single, map_smul, h]

/-- For a family of isometries strong continuity follows from
continuity of the orbit of each word. -/
theorem continuous_of_vectors {Y : Type*} [TopologicalSpace Y] (A : Y → m.Space →ₗᵢ[ℂ] m.Space)
    (h : ∀ u, Continuous fun y => A y (m.vector u)) (x : m.Space) :
    Continuous fun y => A y x := by
  have hc (f : List X →₀ ℂ) : Continuous fun y => A y (m.lift f) := by
    induction f using Finsupp.induction_linear with
    | zero => simp only [map_zero]; exact continuous_const
    | add f g hf hg =>
      simp only [map_add]
      exact hf.add hg
    | single u c =>
      simp only [m.lift_single, map_smul]
      exact (h u).const_smul c
  obtain ⟨g, hg, hx⟩ := mem_closure_iff_seq_limit.mp (m.dense_lift x)
  choose f he using hg
  have hf : Tendsto (fun i => m.lift (f i)) atTop (𝓝 x) := hx.congr (fun i => (he i).symm)
  have ht : TendstoUniformly (fun i y => A y (m.lift (f i))) (fun y => A y x) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with i hi
    intro y
    rw [LinearIsometry.dist_map, dist_comm]
    exact hi
  exact ht.continuous (Eventually.of_forall fun i => hc (f i)).frequently

end UniqueCFT.GNS.Family
end
