module

public import UniqueCFT.Analysis.Rigidity.Curve.Slope
public import UniqueCFT.Analysis.Rigidity.Curve.Vertical

/-! Real analytic curve selection. In a recurrent cone choose a
regular direction, project the prepared signs, and lift the resulting
lower-dimensional arc by a single integral ramification. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set SignType
open scoped Topology

namespace Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] {p : ι → E → ℝ} {k : ι → SignType}
    {R L : E →L[ℝ] ℝ} {v : E}

theorem in_slope (hE : SignSelect R.ker)
    (hp : ∀ i, AnalyticAt ℝ (p i) 0) (hv : R v = 1) (hg : ∀ i, OnLine (p i) v)
    (hx : ∃ᶠ x in 𝓝 (0:E), (∀ i, sign (p i x) = k i) ∧ |R x| < |L (x - R x • v)|) :
    ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, sign (p i (γ t)) = k i := by
  let a : Axis (ContinuousLinearMap.id ℝ E) := ⟨R,v,hv,hv.trans_ne one_ne_zero⟩
  let f (i : ι) := p i ∘ a.split.symm
  let H := L.comp a.Slice.subtypeL
  have he : a.split.symm ((0:a.Slice),0) = 0 := map_zero _
  have hf (i : ι) : AnalyticAt ℝ (f i) (0,0) :=
    (hp i).comp_of_eq ((a.split.symm : a.Slice × ℝ →L[ℝ] E).analyticAt _) he
  have ht : Tendsto a.split.symm (𝓝 ((0:a.Slice),(0:ℝ))) (𝓝 0) :=
    a.split.symm.continuous.tendsto' _ _ he
  have hr (i : ι) : RegularTest (f i) := by
    rcases hg i with h|h
    · exact Or.inl (ht.eventually h)
    right
    intro h'
    apply h
    filter_upwards [h'] with t ht
    change p i ((0:E) + t • v) = 0 at ht
    rwa [zero_add] at ht
  have hs : Tendsto a.split (𝓝 0) (𝓝 ((0:a.Slice),(0:ℝ))) :=
    a.split.continuous.tendsto' _ _ (map_zero _)
  have hu : ∃ᶠ z in 𝓝 ((0:a.Slice),(0:ℝ)),
      (∀ i, sign (f i z) = k i) ∧ |z.2| < |H z.1| := by
    apply hs.frequently
    apply hx.mono
    intro x h
    refine ⟨fun i => ?_,h.2⟩
    change sign (p i (a.split.symm (a.split x))) = k i
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact h.1 i
  obtain ⟨δ,hδ,h₀,hh⟩ := vertical hE f k hf hr hu
  exact ⟨a.split.symm ∘ δ,((a.split.symm : a.Slice × ℝ →L[ℝ] E).analyticAt _).comp hδ,
    by rw [Function.comp_apply,h₀,map_zero],hh⟩

theorem step (ih : ∀ W : Submodule ℝ E, Module.finrank ℝ W < Module.finrank ℝ E →
    SignSelect W) : SignSelect E := by
  intro ι _ p k hp hx
  by_cases h : ∀ i, sign (p i 0) = k i
  · exact ⟨fun _ => 0,analyticAt_const,rfl,.of_forall fun _ => h⟩
  obtain ⟨R,hr⟩ := positive_reading hx h
  by_cases hi : Function.Injective R
  · obtain ⟨x,_,hu⟩ := hr.exists
    have hn : ∃ x, R x ≠ 0 := ⟨x,hu.ne'⟩
    obtain ⟨v,hv,_⟩ := choose_direction hp hn hn
    exact ray hp hi hv hr
  obtain ⟨v,L,hv,hg,hs⟩ := slope hp hi hr
  have hd : Module.finrank ℝ R.ker + 1 = Module.finrank ℝ E :=
    (show Axis (ContinuousLinearMap.id ℝ E) from ⟨R,v,hv,hv.trans_ne one_ne_zero⟩).dimension
  exact in_slope (ih R.ker (by omega)) hp hv hg hs

end Curve

theorem sign_select (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : SignSelect E := by
  generalize hdim : Module.finrank ℝ E = n
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    apply Curve.step
    intro W hw
    exact ih _ (hw.trans_eq hdim) W rfl

theorem curve_select (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CurveSelect E :=
  SignSelect.curve (sign_select E)

end UniqueCFT.Rigidity
end
