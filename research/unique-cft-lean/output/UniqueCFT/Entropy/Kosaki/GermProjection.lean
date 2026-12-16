module

public import UniqueCFT.Entropy.Kosaki.Extraction
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Strong convergence of projections onto moving record spaces.

Only the limiting bulk Hilbert space E is required to be separable.
The upper bound localizes weak limits tested against the embedded bulk,
not arbitrary weak limits in the ambient coupling space H. The projection
norm identity rules out residual energy orthogonal to the bulk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set Submodule ContinuousLinearMap
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem projection_dist_le (A : Submodule ℝ E) [A.HasOrthogonalProjection] (x y : E) :
    dist (A.starProjection x) (A.starProjection y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact A.norm_starProjection_apply_le _

private theorem projection_energy (A : Submodule ℝ H) [A.HasOrthogonalProjection] (u : H) :
    ⟪u, A.starProjection u⟫ = ‖A.starProjection u‖ ^ 2 := by
  have h := starProjection_inner_eq_zero u _ (A.starProjection_apply_mem u)
  rwa [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] at h

variable {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]

/-- Every germ vector is recovered strongly from the lattice records. -/
def GermRecovery (J : E →ₗᵢ[ℝ] H) (P : Submodule ℝ E)
    (Q : ℕ → Submodule ℝ H) [∀ n, (Q n).HasOrthogonalProjection] : Prop :=
  ∀ b ∈ P, Tendsto (fun n => (Q n).starProjection (J b)) atTop (𝓝 (J b))

/-- The weaker upper condition needed on a dense family D of bounded
bulk tests. Only pairings with bulk vectors are passed to the limit. -/
def GermLocality (J : E →ₗᵢ[ℝ] H) (P : Submodule ℝ E)
    (Q : ℕ → Submodule ℝ H) [∀ n, (Q n).HasOrthogonalProjection] (D : Set E) : Prop :=
  ∀ x ∈ D, ∀ k : ℕ → ℕ, StrictMono k → ∀ y : E,
    (∀ a : E, Tendsto (fun n => ⟪J a, (Q (k n)).starProjection (J x)⟫)
      atTop (𝓝 ⟪a, y⟫)) → y ∈ P

theorem germ_projection_of_weak (hrec : GermRecovery J P Q)
    {k : ℕ → ℕ} (hk : StrictMono k) {x y : E} (hy : y ∈ P)
    (hw : ∀ a : E, Tendsto (fun n => ⟪J a, (Q (k n)).starProjection (J x)⟫)
      atTop (𝓝 ⟪a, y⟫)) :
    Tendsto (fun n => (Q (k n)).starProjection (J x)) atTop (𝓝 (J (P.starProjection x))) := by
  have hl := (hrec _ (P.starProjection_apply_mem x)).comp hk.tendsto_atTop
  have h₁ := hw (x - P.starProjection x)
  have h₂ := (tendsto_const_nhds (x := J (x - P.starProjection x))).inner (𝕜 := ℝ) hl
  rw [starProjection_inner_eq_zero x y hy] at h₁
  rw [J.inner_map_map, starProjection_inner_eq_zero x _ (P.starProjection_apply_mem x)] at h₂
  have ht : Tendsto (fun n => (Q (k n)).starProjection (J (x - P.starProjection x)))
      atTop (𝓝 0) := by
    have he := h₁.sub h₂
    simp only [Function.comp_apply, ← inner_sub_right, ← map_sub, projection_energy, sub_zero] at he
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using he.sqrt
  simpa only [Function.comp_apply, map_sub, sub_add_cancel, zero_add] using ht.add hl

/-- Contractions that converge on a dense family converge on moving
strong inputs. -/
theorem projection_tendsto_of_dense {D : Set E} (hd : Dense D)
    (h : ∀ x ∈ D, Tendsto (fun n => (Q n).starProjection (J x))
      atTop (𝓝 (J (P.starProjection x)))) {u : ℕ → H} {x : E}
    (hu : Tendsto u atTop (𝓝 (J x))) :
    Tendsto (fun n => (Q n).starProjection (u n)) atTop (𝓝 (J (P.starProjection x))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy, hD⟩ := Metric.dense_iff.mp hd x (ε / 4) (by positivity)
  have hxy : dist y x < ε / 4 := hy
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp (h y hD) (ε / 4) (by positivity)] with n hn hv
  refine (dist_triangle4 _ ((Q n).starProjection (J y)) (J (P.starProjection y)) _).trans_lt ?_
  have ha := (projection_dist_le (Q n) (u n) (J y)).trans (dist_triangle _ (J x) _)
  rw [J.dist_map, dist_comm x y] at ha
  rw [J.dist_map]
  linarith only [ha, hxy, hn, hv, projection_dist_le P y x]

variable [TopologicalSpace.SeparableSpace E] [CompleteSpace E] [CompleteSpace H]

/-- Strong convergence on the full coupling from inner recovery and
locality of weak limits compressed to the bulk. -/
theorem germ_projection_tendsto {D : Set E} (hd : Dense D)
    (hrec : GermRecovery J P Q) (hloc : GermLocality J P Q D)
    {u : ℕ → H} {x : E} (hu : Tendsto u atTop (𝓝 (J x))) :
    Tendsto (fun n => (Q n).starProjection (u n)) atTop (𝓝 (J (P.starProjection x))) := by
  refine projection_tendsto_of_dense hd ?_ hu
  intro z hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  let T (n : ℕ) := (adjoint J.toContinuousLinearMap).comp
    ((Q (φ n)).starProjection.comp J.toContinuousLinearMap)
  have hj : ‖J.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun a => by rw [one_mul]; exact (J.norm_map a).le
  have hb (n : ℕ) : ‖T n‖ ≤ 1 := by
    refine (opNorm_comp_le _ _).trans ?_
    rw [adjoint.norm_map]
    refine (mul_le_of_le_one_left (norm_nonneg _) hj).trans ?_
    exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hj).trans
      (Q (φ n)).starProjection_norm_le)
  obtain ⟨ψ, A, hψ, _, hA⟩ := exists_weak_subsequence hb
  have hw (a : E) :
      Tendsto (fun n => ⟪J a, (Q ((φ ∘ ψ) n)).starProjection (J z)⟫)
        atTop (𝓝 ⟪a, A z⟫) := by
    simpa only [T, Function.comp_apply, ContinuousLinearMap.comp_apply, adjoint_inner_right]
      using! hA a z
  have hy := hloc z hz _ (hφ.comp hψ) _ hw
  have ht := germ_projection_of_weak hrec (hφ.comp hψ) hy hw
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact hbad (ψ n) hn

end UniqueCFT.Entropy.Kosaki
end
