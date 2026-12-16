module

public import UniqueCFT.Analysis.Modular.BoundedOrbit
public import UniqueCFT.Analysis.Modular.Truncation

/-! A bounded commutant vector projects to a bounded vector of the
algebra. The norm bound is retained. This is the real projection step
in the resolvent approach to modular theory. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter ClosedSubmodule
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {A B : E →L[ℂ] E}

private theorem pythagoras {K : ClosedSubmodule ℝ E} {z : E} (hz : z ∈ K) (y : E) :
    ‖z - y‖ ^ 2 = ‖z - proj K y‖ ^ 2 + ‖y - proj K y‖ ^ 2 := by
  have ho : ⟪y - proj K y, z - proj K y⟫_ℝ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (K.sub_mem hz (proj_mem K y))
  conv_lhs => rw [show z - y = z - proj K y - (y - proj K y) by abel]
  rw [norm_sub_sq_real, real_inner_comm, ho]
  ring

/-- Clipped approximants converge to the same projection. -/
theorem clipped_projection_error (hA : A ∈ M) (ha : IsSelfAdjoint A)
    (hB : B ∈ M.commutant) (hb : IsSelfAdjoint B) (Ω : E) :
    ‖cfc (truncate ‖B‖) A Ω - proj (localSpace M Ω) (B Ω)‖ ≤
      ‖A Ω - proj (localSpace M Ω) (B Ω)‖ := by
  have h := truncate_error ha hb (VonNeumannAlgebra.mem_commutant_iff.mp hB _ hA) Ω
  have hm := selfAdjoint_mem (cfc_mem hA (truncate ‖B‖)) (cfc_star _ _).symm Ω
  have hp := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [pythagoras hm, pythagoras (selfAdjoint_mem hA ha Ω)] at hp
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_add_le_add_right hp)

/-- A self-adjoint commutant observable gives a self-adjoint observable
in M after real projection of its vacuum vector, with no increase in
operator norm. -/
theorem bounded_projection (h : Cyclic M.commutant Ω)
    (hB : B ∈ M.commutant) (hb : IsSelfAdjoint B) :
    ∃ A ∈ M, IsSelfAdjoint A ∧ ‖A‖ ≤ ‖B‖ ∧ A Ω = proj (localSpace M Ω) (B Ω) := by
  let p := proj (localSpace M Ω) (B Ω)
  have hp : p ∈ closure (realOrbit M Ω : Set E) := proj_mem (localSpace M Ω) (B Ω)
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hp
  choose A hA ha he using show ∀ n, ∃ A ∈ M, IsSelfAdjoint A ∧ A Ω = x n from hx
  let D (n : ℕ) := cfc (truncate ‖B‖) (A n)
  have hm (n) : D n ∈ M := cfc_mem (hA n) _
  have hd (n) : IsSelfAdjoint (D n) := (cfc_star _ _).symm
  have hbnd (n) : ‖D n‖ ≤ ‖B‖ := truncate_norm (norm_nonneg B) _
  have hv : Tendsto (fun n => D n Ω) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_iff_norm_sub_tendsto_zero.mp ht)
    intro n
    rw [← he]
    exact clipped_projection_error (hA n) (ha n) hB hb _
  obtain ⟨T,hT,hbT,hvT,hlim⟩ := limit_of_vacuum h hm (norm_nonneg B) hbnd hv
  exact ⟨T,hT,selfAdjoint_limit hd hlim,hbT,hvT⟩

/-- The same projection is twice the bounded transform on a
self-adjoint commutant vector. -/
theorem transform_commutant (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hB : B ∈ M.commutant) (hb : IsSelfAdjoint B) :
    ∃ A ∈ M, IsSelfAdjoint A ∧ ‖A‖ ≤ ‖B‖ ∧
      A Ω = (2 : ℝ) • transform (standard h h') (B Ω) := by
  obtain ⟨A,hA,ha,hbA,he⟩ := bounded_projection h' hB hb
  have hu := proj_eq_self.mpr (commutant_le M Ω (selfAdjoint_mem hB hb Ω))
  rw [symplComp, proj_perp] at hu
  have hz := sub_eq_self.mp hu
  refine ⟨A,hA,ha,hbA,?_⟩
  change A Ω = (2 : ℝ) • ((1/2 : ℝ) •
    (proj (localSpace M Ω) (B Ω) + proj (localSpace M Ω).mulI (B Ω)))
  rw [he, hz, add_zero, smul_smul]
  norm_num

end UniqueCFT.Modular
end
