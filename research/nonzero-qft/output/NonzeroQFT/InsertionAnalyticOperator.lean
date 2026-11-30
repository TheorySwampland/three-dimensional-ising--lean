module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Essential self-adjointness for a symmetric insertion operator

The operator is a partially defined linear map on a complex Hilbert space. Its closure is
self-adjoint when both imaginary shifts have dense range on the original domain.
-/

@[expose] public section

open scoped InnerProductSpace NNReal

namespace NonzeroQFT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def shifted (A : H →ₗ.[ℂ] H) (z : ℂ) : A.domain →ₗ[ℂ] H :=
  A.toFun - z • A.domain.subtype

omit [CompleteSpace H] in
private theorem shifted_apply (A : H →ₗ.[ℂ] H) (z : ℂ) (x : A.domain) :
    shifted A z x = A x - z • (x : H) := rfl

private theorem denseRange_shifted_iff {A : H →ₗ.[ℂ] H}
    (hA : Dense (A.domain : Set H)) (z : ℂ) :
    DenseRange (shifted A z) ↔
      ∀ y : A.adjoint.domain, A.adjoint y = star z • (y : H) → (y : H) = 0 := by
  constructor
  · intro hd y hy
    apply hd.eq_zero_of_inner_left ℂ
    intro x
    rw [shifted_apply, inner_sub_right, inner_smul_right,
      ← LinearPMap.adjoint_isFormalAdjoint hA y x, hy, inner_smul_left]
    simp
  · intro hn
    change Dense (((shifted A z).range : Submodule ℂ H) : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff,
      Submodule.orthogonal_closure]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hinner (x : A.domain) : ⟪star z • y, (x : H)⟫_ℂ = ⟪y, A x⟫_ℂ := by
      have hx := ((shifted A z).range.mem_orthogonal' y).1 hy
        (shifted A z x) ⟨x, rfl⟩
      rw [shifted_apply, inner_sub_right, inner_smul_right, sub_eq_zero] at hx
      simpa [inner_smul_left] using hx.symm
    let v : A.adjoint.domain := ⟨y, LinearPMap.mem_adjoint_domain_of_exists y ⟨_, hinner⟩⟩
    exact (Submodule.mem_bot ℂ).2 (hn v (LinearPMap.adjoint_apply_eq hA v hinner))

omit [CompleteSpace H] in
private theorem shifted_norm_sq {A : H →ₗ.[ℂ] H} (hA : A.IsFormalAdjoint A)
    {z : ℂ} (hz : z.re = 0) (hnorm : ‖z‖ = 1) (x : A.domain) :
    ‖shifted A z x‖ ^ 2 = ‖A x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  have him : (⟪A x, (x : H)⟫_ℂ).im = 0 := by
    have h := inner_im_symm (𝕜 := ℂ) (A x) (x : H)
    rw [← hA x x] at h
    change (⟪A x, (x : H)⟫_ℂ).im = -(⟪A x, (x : H)⟫_ℂ).im at h
    linarith
  have hre : (⟪A x, z • (x : H)⟫_ℂ).re = 0 := by
    simp [inner_smul_right, Complex.mul_re, hz, him]
  rw [shifted_apply, norm_sub_sq (𝕜 := ℂ), norm_smul, hnorm, one_mul]
  change ‖A x‖ ^ 2 - 2 * (⟪A x, z • (x : H)⟫_ℂ).re + ‖(x : H)‖ ^ 2 = _
  rw [hre, mul_zero, sub_zero]

private theorem isClosed_range_shifted_closure {A : H →ₗ.[ℂ] H}
    (hA : A.IsFormalAdjoint A) (hclosable : A.IsClosable)
    {z : ℂ} (hz : z.re = 0) (hnorm : ‖z‖ = 1) :
    IsClosed (Set.range (shifted A.closure z)) := by
  let f : H × H →L[ℂ] H :=
    ContinuousLinearMap.snd ℂ H H - z • ContinuousLinearMap.fst ℂ H H
  have hbound : (A.closure.graph : Set (H × H)) ⊆ {p | ‖p‖ ≤ ‖f p‖} := by
    rw [← hclosable.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ (isClosed_le continuous_norm f.continuous.norm)
    intro p hp
    obtain ⟨x, rfl⟩ := (A.mem_graph_iff').1 hp
    change max ‖(x : H)‖ ‖A x‖ ≤ ‖shifted A z x‖
    have hsq := shifted_norm_sq hA hz hnorm x
    rw [max_le_iff]
    constructor <;> nlinarith [sq_nonneg ‖A x‖, sq_nonneg ‖(x : H)‖,
      norm_nonneg (A x), norm_nonneg (x : H), norm_nonneg (shifted A z x)]
  let g : A.closure.graph →L[ℂ] H := f.comp A.closure.graph.subtypeL
  have : CompleteSpace A.closure.graph := hclosable.closure_isClosed.isComplete.completeSpace_coe
  have hanti : AntilipschitzWith 1 g := g.antilipschitz_of_bound fun p => by
    change ‖(p : H × H)‖ ≤ (1 : ℝ≥0) * ‖f p‖
    simpa using hbound p.property
  have hrange : Set.range (shifted A.closure z) = Set.range g := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨⟨_, A.closure.mem_graph x⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨x, hx⟩ := (A.closure.mem_graph_iff').1 p.property
      exact ⟨x, congrArg f hx⟩
  rw [hrange]
  exact hanti.isClosed_range g.uniformContinuous

omit [CompleteSpace H] in
private theorem formalAdjoint_closure_left {A B : H →ₗ.[ℂ] H}
    (h : A.IsFormalAdjoint B) (hc : A.IsClosable) : A.closure.IsFormalAdjoint B := by
  intro x y
  have hg : (A.closure.graph : Set (H × H)) ⊆
      {p | ⟪p.2, (y : H)⟫_ℂ = ⟪p.1, B y⟫_ℂ} := by
    rw [← hc.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ (isClosed_eq (by fun_prop) (by fun_prop))
    intro p hp
    obtain ⟨v, rfl⟩ := (A.mem_graph_iff').1 hp
    exact h v y
  exact hg (A.closure.mem_graph x)

private theorem adjoint_closure_eq {A : H →ₗ.[ℂ] H} (hd : Dense (A.domain : Set H))
    (hc : A.IsClosable) : A.closure.adjoint = A.adjoint := by
  have hd' : Dense (A.closure.domain : Set H) := hd.mono A.le_closure.1
  refine le_antisymm ?_ ((formalAdjoint_closure_left
    (LinearPMap.adjoint_isFormalAdjoint hd).symm hc).le_adjoint hd')
  refine LinearPMap.IsFormalAdjoint.le_adjoint hd ?_
  intro x y
  rw [A.apply_comp_inclusion A.le_closure x]
  exact (LinearPMap.adjoint_isFormalAdjoint hd').symm (Submodule.inclusion A.le_closure.1 x) y

/-- A densely defined symmetric operator is essentially self-adjoint if its two shifts by
`±i` have dense range. -/
theorem insertion_isSelfAdjoint_closure_of_denseRange {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    (hplus : DenseRange fun x : A.domain => A x - Complex.I • (x : H))
    (hminus : DenseRange fun x : A.domain => A x - (-Complex.I) • (x : H)) :
    IsSelfAdjoint A.closure := by
  have hext : A ≤ A.adjoint := hsym.le_adjoint hd
  have hclosed := LinearPMap.adjoint_isClosed hd
  have hc := hclosed.isClosable.leIsClosable hext
  have hle : A.closure ≤ A.adjoint := by
    apply LinearPMap.le_of_le_graph
    rw [← hc.graph_closure_eq_closure_graph]
    exact A.graph.topologicalClosure_minimal (LinearPMap.le_graph_of_le hext) hclosed
  have hrange : IsClosed (Set.range (shifted A.closure Complex.I)) :=
    isClosed_range_shifted_closure hsym hc Complex.I_re Complex.norm_I
  have hsurj : Function.Surjective (shifted A.closure Complex.I) := by
    have hsub : Set.range (shifted A Complex.I) ⊆ Set.range (shifted A.closure Complex.I) := by
      rintro _ ⟨x, rfl⟩
      refine ⟨Submodule.inclusion A.le_closure.1 x, ?_⟩
      simp only [shifted_apply, ← A.apply_comp_inclusion A.le_closure x, Submodule.coe_inclusion]
    have hδ : Dense (Set.range (shifted A.closure Complex.I)) := hplus.mono hsub
    intro y
    change y ∈ Set.range (shifted A.closure Complex.I)
    simpa only [hrange.closure_eq] using hδ y
  have hker : ∀ y : A.adjoint.domain, A.adjoint y = Complex.I • (y : H) → (y : H) = 0 := by
    simpa [Complex.star_def] using (denseRange_shifted_iff hd (-Complex.I)).1 hminus
  rw [LinearPMap.isSelfAdjoint_def, adjoint_closure_eq hd hc]
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  refine le_antisymm hle.1 ?_
  intro y hy
  let v : A.adjoint.domain := ⟨y, hy⟩
  obtain ⟨x, hx⟩ := hsurj (A.adjoint v - Complex.I • y)
  let w : A.adjoint.domain := Submodule.inclusion hle.1 x
  have heig : A.adjoint (v - w) = Complex.I • ((v - w : A.adjoint.domain) : H) := by
    rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub]
    change A.adjoint v - A.adjoint (Submodule.inclusion hle.1 x) = _
    rw [← A.closure.apply_comp_inclusion hle x]
    change A.adjoint v - A.closure x = Complex.I • y - Complex.I • (x : H)
    rw [shifted_apply] at hx
    rw [sub_eq_iff_eq_add.mp hx]
    abel
  have hv := hker (v - w) heig
  change y - (x : H) = 0 at hv
  exact sub_eq_zero.mp hv ▸ x.property

/-- A densely defined symmetric operator is essentially self-adjoint when its adjoint has
no nonzero eigenvector at either `i` or `-i`. -/
theorem insertion_isSelfAdjoint_closure_of_noDeficiency {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    (hplus : ∀ y : A.adjoint.domain, A.adjoint y = Complex.I • (y : H) → (y : H) = 0)
    (hminus : ∀ y : A.adjoint.domain, A.adjoint y = (-Complex.I) • (y : H) → (y : H) = 0) :
    IsSelfAdjoint A.closure := by
  apply insertion_isSelfAdjoint_closure_of_denseRange hd hsym
  · change DenseRange (shifted A Complex.I)
    exact (denseRange_shifted_iff hd Complex.I).2 (by simpa [Complex.star_def] using hminus)
  · change DenseRange (shifted A (-Complex.I))
    exact (denseRange_shifted_iff hd (-Complex.I)).2 (by simpa [Complex.star_def] using hplus)

end NonzeroQFT
