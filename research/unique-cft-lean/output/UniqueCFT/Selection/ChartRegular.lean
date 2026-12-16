module

public import UniqueCFT.Selection.ChartSubset

/-! A condition on the finite dimensional analytic drift alone.
Within every non-isolated family of its zeros through the origin we
require just one zero admitting a controlled contraction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Selection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ContractsOnZeros (f : E → E) : Prop :=
  ∀ A : Set E, 0 ∈ A → (∀ x ∈ A, AnalyticAt ℝ f x) → (∀ x ∈ A, f x = 0) →
    (∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) →
      ∃ x ∈ A, LocalContraction (fun z => ‖f (x+z)‖)

theorem ContractsOnZeros.rank_two [FiniteDimensional ℝ E] {f : E → E}
    (hd : Module.finrank ℝ E ≤ 2) : ContractsOnZeros f :=
  fun _ h₀ hf hz hne => AnalyticSupport.rank_two ⟨0,h₀⟩ hf hz hd hne

namespace Germ

variable [CompleteSpace E] {T : E → E} {A : Set E} {q : E} (M : Germ T q)

theorem regular_nearby (hT : AnalyticAt ℝ T q)
    (h : ContractsOnZeros M.drift) (hq₀ : q ∈ A)
    (hf : ∀ᶠ x in 𝓝 q, x ∈ A → T x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ LocalContraction (fun z => ‖M.shifted x z‖) := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have hg := M.coordinate_limit.eventually (M.analytic_drift hT).eventually_analyticAt
  have hc : Continuous M.coordinate :=
    M.project.continuous.comp (continuous_id.sub continuous_const)
  rw [frequently_iff_forall_eventually_exists_and]
  intro P hP
  have hi := (hP.and hf).and ((hne.and M.fixed_lift).and hg)
  obtain ⟨V,hV,ho,hq⟩ := eventually_nhds_iff.mp hi
  let B := M.coordinate '' (A ∩ V)
  have h₀ : (0 : M.Base) ∈ B := ⟨q,⟨hq₀,hq⟩,by rw [coordinate,sub_self,map_zero]⟩
  have h₁ : ∀ z ∈ B, AnalyticAt ℝ M.drift z := by
    rintro _ ⟨y,⟨_,hy⟩,rfl⟩
    exact (hV _ hy).2.2
  have hl (y : E) (hy : y ∈ A) (hv : y ∈ V) :
      M.drift (M.coordinate y) = 0 ∧ M.lift (M.coordinate y) = y :=
    (hV _ hv).2.1.2 ((hV _ hv).1.2 hy)
  have h₂ : ∀ z ∈ B, M.drift z = 0 := by
    rintro _ ⟨y,⟨hy,hv⟩,rfl⟩
    exact (hl _ hy hv).1
  have h₄ : ∀ z ∈ B, ∃ᶠ w in 𝓝 z, w ∈ B ∧ w ≠ z := by
    rintro _ ⟨y,⟨hy,hv⟩,rfl⟩
    apply (hc.tendsto y).frequently
    apply (((hV _ hv).2.1.1 hy).and_eventually (ho.eventually_mem hv)).mono
    rintro w ⟨⟨hw,hn⟩,hw'⟩
    refine ⟨⟨w,⟨hw,hw'⟩,rfl⟩,?_⟩
    intro he
    exact hn ((hl _ hw hw').2.symm.trans ((congrArg M.lift he).trans (hl _ hy hv).2))
  obtain ⟨_,⟨y,⟨hy,hv⟩,rfl⟩,he⟩ := h B h₀ h₁ h₂ h₄
  exact ⟨y,⟨hy,he⟩,(hV _ hv).1.1⟩

end Germ
end UniqueCFT.Rigidity
end
