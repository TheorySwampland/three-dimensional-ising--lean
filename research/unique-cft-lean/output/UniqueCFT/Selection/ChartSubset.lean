module

public import UniqueCFT.Analysis.Rigidity.FixedKernel
public import UniqueCFT.Selection.ChartNearby

/-! Choosing a regular point from a local subset of fixed points.
Only within the chosen subset must other fixed points accumulate.
The conclusion controls all physical steps near the selected point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter Set Selection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T U : E → E} {D A : Set E} {q : E} (M : Germ T q)

theorem nearby_contraction (hT : AnalyticAt ℝ T q)
    (ha : ∃ᶠ x in 𝓝 q, x ∈ A ∧ Module.finrank ℝ (FixedKernel T x) ≤ 2)
    (hf : ∀ᶠ x in 𝓝 q, x ∈ A → T x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ LocalContraction (fun z => ‖M.shifted x z‖) := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have hh := M.coordinate_limit.eventually (M.kernel_drift hT)
  have hg := M.coordinate_limit.eventually (M.analytic_drift hT).eventually_analyticAt
  have hc : Continuous M.coordinate :=
    M.project.continuous.comp (continuous_id.sub continuous_const)
  rw [frequently_iff_forall_eventually_exists_and]
  intro P hP
  have hi := (hP.and hf).and ((hne.and M.fixed_lift).and (hh.and hg))
  obtain ⟨V,hV,ho,hq⟩ := eventually_nhds_iff.mp hi
  obtain ⟨x,⟨hx,hd⟩,hx'⟩ := (ha.and_eventually (ho.eventually_mem hq)).exists
  let B := M.coordinate '' (A ∩ V)
  have h₀ : M.coordinate x ∈ B := ⟨x,⟨hx,hx'⟩,rfl⟩
  have h₁ : ∀ z ∈ B, AnalyticAt ℝ M.drift z := by
    rintro _ ⟨y,⟨_,hy⟩,rfl⟩
    exact (hV _ hy).2.2.2
  have hl (y : E) (hy : y ∈ A) (hv : y ∈ V) :
      M.drift (M.coordinate y) = 0 ∧ M.lift (M.coordinate y) = y :=
    (hV _ hv).2.1.2 ((hV _ hv).1.2 hy)
  have h₂ : ∀ z ∈ B, M.drift z = 0 := by
    rintro _ ⟨y,⟨hy,hv⟩,rfl⟩
    exact (hl _ hy hv).1
  have h₃ : Module.finrank ℝ (fderiv ℝ M.drift (M.coordinate x)).ker ≤ 2 := by
    rw [(hV _ hx').2.2.1,(hl _ hx hx').2]
    exact hd
  have h₄ : ∀ z ∈ B, ∃ᶠ w in 𝓝 z, w ∈ B ∧ w ≠ z := by
    rintro _ ⟨y,⟨hy,hv⟩,rfl⟩
    apply (hc.tendsto y).frequently
    apply (((hV _ hv).2.1.1 hy).and_eventually (ho.eventually_mem hv)).mono
    rintro w ⟨⟨hw,hn⟩,hw'⟩
    refine ⟨⟨w,⟨hw,hw'⟩,rfl⟩,?_⟩
    intro he
    exact hn ((hl _ hw hw').2.symm.trans ((congrArg M.lift he).trans (hl _ hy hv).2))
  obtain ⟨_,⟨y,⟨hy,hv⟩,rfl⟩,he⟩ := AnalyticSupport.near_kernel_two h₀ h₁ h₂ h₃ h₄
  exact ⟨y,⟨hy,he⟩,(hV _ hv).1.1⟩

theorem nearby_energy (hT : AnalyticAt ℝ T q)
    {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ} (h : Relative G M.drift)
    (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y)
    (ha : ∃ᶠ x in 𝓝 q, x ∈ A ∧ Module.finrank ℝ (FixedKernel T x) ≤ 2)
    (hf : ∀ᶠ x in 𝓝 q, x ∈ A → T x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ EnergyAt D U x := by
  apply ((M.nearby_contraction hT ha hf hne).and_eventually
    (hf.and (M.near_contraction h hu))).mono
  exact fun _ ⟨⟨hx,hc⟩,hfix,he⟩ => ⟨hx,he (hfix hx) hc⟩

theorem kernel_base (hT : AnalyticAt ℝ T q) :
    Module.finrank ℝ M.Base = Module.finrank ℝ (FixedKernel T q) := by
  have h := (M.kernel_drift hT).self_of_nhds
  have : FiniteDimensional ℝ M.Base := M.split.finite
  rwa [M.drift_derivative.hasFDerivAt.fderiv,M.lift_zero,
    show (0 : M.Base →L[ℝ] M.Base).ker = ⊤ by ext; simp,finrank_top] at h

theorem nearby_of_rank_two (hT : AnalyticAt ℝ T q)
    {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ} (h : Relative G M.drift)
    (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y)
    (ha : q ∈ A) (hd : Module.finrank ℝ M.Base ≤ 2)
    (hf : ∀ᶠ x in 𝓝 q, x ∈ A → T x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ EnergyAt D U x := by
  rw [M.kernel_base hT] at hd
  exact M.nearby_energy hT h hu (frequently_nhds_iff.mpr fun _ hx _ =>
    ⟨q,hx,ha,hd⟩) hf hne

end UniqueCFT.Rigidity.Germ
end
