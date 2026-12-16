module

public import UniqueCFT.Analysis.Modular.Algebra

/-! On a uniformly bounded subset of an algebra with cyclic commutant,
convergence on the vacuum implies strong convergence. The limit belongs
to the original algebra by the double commutant property. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω ξ : E} {A : ℕ → E →L[ℂ] E} {R : ℝ}

/-- The Cauchy estimate extends from the dense commutant orbit. -/
theorem cauchy_of_vacuum (h : Cyclic M.commutant Ω) (hA : ∀ n, A n ∈ M)
    (hR : 0 ≤ R) (hb : ∀ n, ‖A n‖ ≤ R) (ht : Tendsto (fun n => A n Ω) atTop (𝓝 ξ))
    (x : E) : CauchySeq (fun n => A n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := h.exists_dist_lt x (show 0 < ε / 3 / (R + 1) by positivity)
  let y := B.val Ω
  have hx : R * ‖x-y‖ < ε / 3 := by
    have h₁ : dist x y * (R + 1) < ε / 3 := (lt_div_iff₀ (by positivity)).mp hB
    rw [dist_eq_norm] at h₁
    nlinarith [norm_nonneg (x-y)]
  have hv (n) : dist (A n x) (A n y) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact ((A n).le_of_opNorm_le (hb n) _).trans_lt hx
  have hy : Tendsto (fun n => A n y) atTop (𝓝 (B.val ξ)) := by
    refine ((B.val.continuous.tendsto _).comp ht).congr fun n => ?_
    exact DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp B.property _ (hA n)).symm Ω
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have he : dist (A m y) (A n y) < ε/3 := hN m hm n hn
  exact (dist_triangle _ (A m y) _).trans_lt (by
    linarith [hv m, hv n, dist_triangle (A m y) (A n y) (A n x), dist_comm (A n x) (A n y)])

/-- Strong closure on bounded sets, with the same norm bound and an
explicit value at the cyclic separating vector. -/
theorem limit_of_vacuum (h : Cyclic M.commutant Ω) (hA : ∀ n, A n ∈ M)
    (hR : 0 ≤ R) (hb : ∀ n, ‖A n‖ ≤ R) (ht : Tendsto (fun n => A n Ω) atTop (𝓝 ξ)) :
    ∃ T ∈ M, ‖T‖ ≤ R ∧ T Ω = ξ ∧ ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (T x)) := by
  choose B hB using fun x => cauchySeq_tendsto_of_complete (cauchy_of_vacuum h hA hR hb ht x)
  let L : E →ₗ[ℂ] E := {
    toFun := B
    map_add' := fun x y => tendsto_nhds_unique (hB (x+y))
      (((hB x).add (hB y)).congr fun _ => (map_add _ _ _).symm)
    map_smul' := fun c x => tendsto_nhds_unique (hB (c • x))
      (((hB x).const_smul c).congr fun _ => (map_smul _ _ _).symm) }
  have hl (x : E) : ‖L x‖ ≤ R * ‖x‖ :=
    le_of_tendsto' (hB x).norm fun n => (A n).le_of_opNorm_le (hb n) x
  let T := L.mkContinuous R hl
  refine ⟨T, ?_, ContinuousLinearMap.opNorm_le_bound _ hR hl,
    tendsto_nhds_unique (hB Ω) ht, hB⟩
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro Y hY
  apply ContinuousLinearMap.ext
  intro x
  exact tendsto_nhds_unique (((Y.continuous.tendsto _).comp (hB x)).congr fun n =>
    DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hY _ (hA n)).symm x) (hB (Y x))

/-- Self-adjointness passes to a strong limit with no uniform estimate on
the convergence rate. -/
theorem selfAdjoint_limit {T : E →L[ℂ] E} (hA : ∀ n, IsSelfAdjoint (A n))
    (ht : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (T x))) : IsSelfAdjoint T := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  exact tendsto_nhds_unique
    (((ht x).inner tendsto_const_nhds).congr fun n =>
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hA n)).apply_clm x y)
    (tendsto_const_nhds.inner (ht y))

end UniqueCFT.Modular
end
