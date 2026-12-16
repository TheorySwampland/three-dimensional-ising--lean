module

public import UniqueCFT.Selection.ChartSubspace
public import UniqueCFT.Analysis.Rigidity.Chain.MildCenter

/-! A finite polygon speed in Euclidean coordinates and a short descent at one point of each
non-isolated family of zeros suffice for control of the full
analytic map. Both geometric conditions live on the finite center. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Selection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def MildSpeedsOnZeros (f : E → E) : Prop :=
  ∀ A : Set E, 0 ∈ A → (∀ x ∈ A, AnalyticAt ℝ f x) → (∀ x ∈ A, f x = 0) →
    (∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) →
      ∃ x ∈ A, Chain.LocalMildSpeed (fun z => f (x+z))

namespace Germ

variable [CompleteSpace E] {T U : E → E} {A D : Set E} {q : E} (M : Germ T q)

theorem near_mild {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}
    (h : Relative G M.drift) (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y) :
    ∀ᶠ p in 𝓝 q, T p = p → Chain.LocalMild (M.shifted p) → EnergyAt D U p := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  obtain ⟨_,ha,_,hL,hc⟩ := h.near_mild_centers
  filter_upwards [M.near_energy ha hL hu,M.coordinate_limit.eventually hc,M.fixed_lift]
    with p hp hd hf hfix hcon
  obtain ⟨H,h₁,h₂,h₃⟩ := hd (hf hfix).1 hcon
  exact hp hfix H h₁ h₂ h₃

theorem regular_mild_nearby (hT : AnalyticAt ℝ T q)
    (h : MildSpeedsOnZeros M.drift) (hq₀ : q ∈ A)
    (hf : ∀ᶠ x in 𝓝 q, x ∈ A → T x = x)
    (hne : ∀ᶠ x in 𝓝 q, x ∈ A → ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ᶠ x in 𝓝 q, x ∈ A ∧ Chain.LocalMild (M.shifted x) := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have hg := M.coordinate_limit.eventually (M.analytic_drift hT).eventually_analyticAt
  have hc : Continuous M.coordinate :=
    M.project.continuous.comp (continuous_id.sub continuous_const)
  rw [frequently_iff_forall_eventually_exists_and]
  intro P hP
  obtain ⟨V,hV,ho,hq⟩ := eventually_nhds_iff.mp
    ((hP.and hf).and ((hne.and M.fixed_lift).and hg))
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
  have h₃ : ∀ z ∈ B, ∃ᶠ w in 𝓝 z, w ∈ B ∧ w ≠ z := by
    rintro _ ⟨y,⟨hy,hv⟩,rfl⟩
    apply (hc.tendsto y).frequently
    apply (((hV _ hv).2.1.1 hy).and_eventually (ho.eventually_mem hv)).mono
    rintro w ⟨⟨hw,hn⟩,hw'⟩
    refine ⟨⟨w,⟨hw,hw'⟩,rfl⟩,?_⟩
    intro he
    exact hn ((hl _ hw hw').2.symm.trans ((congrArg M.lift he).trans (hl _ hy hv).2))
  obtain ⟨_,⟨y,⟨hy,hv⟩,rfl⟩,he⟩ := h B h₀ h₁ h₂ h₃
  have hs : AnalyticAt ℝ (M.shifted y) 0 := by
    have ht : AnalyticAt ℝ M.drift (M.coordinate y+0) := by
      rw [add_zero]
      exact (hV _ hv).2.2
    exact ht.comp (f := fun z => M.coordinate y+z) (analyticAt_const.add analyticAt_id)
  have hz : M.shifted y 0 = 0 := by rw [shifted,add_zero,(hl _ hy hv).1]
  exact ⟨y,⟨hy,he.localMild hs hz⟩,(hV _ hv).1.1⟩

theorem mild_control {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}
    (hb : Relative G M.drift) (h : MildSpeedsOnZeros M.drift) (ht : AnalyticAt ℝ T q) :
    M.Control := by
  intro S hx hf hp D'
  have hg := M.near_mild (D := D') (U := T) hb (.of_forall fun _ _ => rfl)
  apply ((M.regular_mild_nearby ht h hx hf hp).and_eventually (hf.and hg)).mono
  exact fun _ ⟨⟨hy,hc⟩,hf',hg'⟩ => ⟨hy,hg' (hf' hy) hc⟩

theorem control_of_mild {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}
    (hb : Relative G M.drift) (h : Chain.AnalyticMotion) (ht : AnalyticAt ℝ T q) :
    M.Control := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  refine M.mild_control hb ?_ ht
  intro A h₀ ha hz _
  refine ⟨0,h₀,?_⟩
  simpa only [zero_add] using h.at_zero (ha 0 h₀) (hz 0 h₀)

end Germ
end UniqueCFT.Rigidity
end

