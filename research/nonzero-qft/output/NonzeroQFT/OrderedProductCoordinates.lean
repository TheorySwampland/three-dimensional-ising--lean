module

public import NonzeroQFT.OrderedTubePropagation

/-! Product coordinates for real-cube propagation on ordered point and gap tubes. -/

@[expose] public section
noncomputable section

namespace NonzeroQFT

open Filter Set

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The sup norms of flat and curried finite products agree. -/
def complexCurryIsometry : (ι × κ → ℂ) ≃ₗᵢ[ℂ] (ι → κ → ℂ) where
  toLinearEquiv := LinearEquiv.curry ℂ ℂ ι κ
  norm_map' f := by
    change ‖Function.curry f‖ = ‖f‖
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun i =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j => norm_le_pi_norm f (i, j)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (Function.curry f))).mpr fun p =>
        (norm_le_pi_norm (Function.curry f p.1) p.2).trans
          (norm_le_pi_norm (Function.curry f) p.1)

/-- Currying finite complex product coordinates preserves the sup norm. -/
def complexCurry : (ι × κ → ℂ) ≃L[ℂ] (ι → κ → ℂ) :=
  complexCurryIsometry.toContinuousLinearEquiv

@[simp] theorem complexCurry_apply (z : ι × κ → ℂ) (i : ι) (j : κ) :
    complexCurry z i j = z (i, j) := rfl

@[simp] theorem complexCurry_symm_apply (z : ι → κ → ℂ) (p : ι × κ) :
    complexCurry.symm z p = z p.1 p.2 := rfl

@[simp] theorem complexCurry_real (x : ι × κ → ℝ) :
    complexCurry (fun p => (x p : ℂ)) = fun i j => (x (i, j) : ℂ) := rfl

theorem isometry_complexCurry : Isometry (complexCurry (ι := ι) (κ := κ)) :=
  complexCurryIsometry.isometry

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- A40 dyadic convergence in the curried coordinates of an ordered product. -/
theorem exists_holomorphic_limit_of_dyadic_real_cube_curry [CompleteSpace H]
    {U : Set (ι → κ → ℂ)} (hU : IsOpen U) (hconv : Convex ℝ U)
    {c : ι → κ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : Metric.ball (fun i j => (c i j : ℂ)) r ⊆ U)
    {F : ℕ → (ι → κ → ℂ) → H} (hF : ∀ j, DifferentiableOn ℂ (F j) U)
    {C D a b : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : 0 < a) (hb : 0 < b)
    (hglobal : ∀ᶠ j in atTop, ∀ z ∈ U, ‖F (j + 1) z - F j z‖ ≤ C * D ^ j)
    (hreal : ∀ᶠ j in atTop, ∀ x : ι → κ → ℝ,
      (fun i k => (x i k : ℂ)) ∈ Metric.ball (fun i k => (c i k : ℂ)) r →
      ‖F (j + 1) (fun i k => (x i k : ℂ)) - F j (fun i k => (x i k : ℂ))‖ ≤
        C * D ^ j * Real.exp (-(b * Real.exp (a * (4 : ℝ) ^ j)))) :
    ∃ G : (ι → κ → ℂ) → H, DifferentiableOn ℂ G U ∧ TendstoLocallyUniformlyOn F G atTop U := by
  let e : (ι × κ → ℂ) ≃L[ℂ] (ι → κ → ℂ) := complexCurry
  have he : Isometry e := isometry_complexCurry
  let V := e ⁻¹' U
  have hmaps : MapsTo e V U := fun _ hz => hz
  let center (p : ι × κ) : ℝ := c p.1 p.2
  let centerℂ (p : ι × κ) : ℂ := center p
  have hopen : IsOpen V := hU.preimage e.continuous
  have hconvex : Convex ℝ V :=
    hconv.linear_preimage (e.toLinearEquiv.restrictScalars ℝ).toLinearMap
  have hball {z : ι × κ → ℂ} (hz : z ∈ Metric.ball centerℂ r) :
      e z ∈ Metric.ball (fun i k => (c i k : ℂ)) r := by
    change dist (e z) (e centerℂ) < r
    exact (he.dist_eq z centerℂ).trans_lt (Metric.mem_ball.mp hz)
  have hcenter : Metric.ball centerℂ r ⊆ V := fun z hz => hc (hball hz)
  let W (j : ℕ) : (ι × κ → ℂ) → H := F j ∘ e
  have hW (j : ℕ) : DifferentiableOn ℂ (W j) V :=
    (hF j).comp e.toContinuousLinearMap.differentiable.differentiableOn hmaps
  have hWglobal : ∀ᶠ j in atTop, ∀ z ∈ V, ‖W (j + 1) z - W j z‖ ≤ C * D ^ j :=
    hglobal.mono fun _ hj z hz => hj (e z) (hmaps hz)
  have hWreal : ∀ᶠ j in atTop, ∀ x : ι × κ → ℝ,
      (fun p => (x p : ℂ)) ∈ Metric.ball centerℂ r →
      ‖W (j + 1) (fun p => (x p : ℂ)) - W j (fun p => (x p : ℂ))‖ ≤
        C * D ^ j * Real.exp (-(b * Real.exp (a * (4 : ℝ) ^ j))) := by
    filter_upwards [hreal] with j hj
    intro x hx
    have hx' : (fun i k => (x (i, k) : ℂ)) ∈ Metric.ball (fun i k => (c i k : ℂ)) r := by
      simpa only [e, complexCurry_real] using hball (z := fun p => (x p : ℂ)) hx
    have hbound := hj (fun i k => x (i, k)) hx'
    simpa only [W, e, Function.comp_apply, complexCurry_real] using hbound
  obtain ⟨G, hG, hlim⟩ := exists_holomorphic_limit_of_dyadic_real_cube
    hopen hconvex (c := center) hr hcenter hW hC hD ha hb hWglobal hWreal
  have hinv : MapsTo e.symm U V := fun z hz => by
    change e (e.symm z) ∈ U
    rwa [e.apply_symm_apply]
  refine ⟨G ∘ e.symm, hG.comp e.symm.toContinuousLinearMap.differentiable.differentiableOn hinv, ?_⟩
  simpa only [W, Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    hlim.comp e.symm hinv e.symm.continuous.continuousOn

end NonzeroQFT

end
