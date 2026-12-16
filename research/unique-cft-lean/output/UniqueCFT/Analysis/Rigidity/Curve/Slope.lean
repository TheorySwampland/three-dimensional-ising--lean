module

public import UniqueCFT.Analysis.Rigidity.Curve.Generic
public import UniqueCFT.Analysis.Rigidity.Curve.Lift
import Mathlib.Tactic.Linarith

/-! Arrange a strict width bound on the last coordinate of recurrent
witnesses. Two sheared complements to the same hyperplane suffice.
In dimension one a ray already supplies the required analytic curve. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Filter Set SignType
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {p : ι → E → ℝ} {k : ι → SignType}
    {P : E → Prop} {R : E →L[ℝ] ℝ} {v : E}

theorem positive_reading [FiniteDimensional ℝ E] (h : ∃ᶠ x in 𝓝 (0:E), P x)
    (hn : ¬P 0) : ∃ R : E →L[ℝ] ℝ, ∃ᶠ x in 𝓝 (0:E), P x ∧ 0 < R x := by
  let b := Module.finBasis ℝ E
  have ht : ∃ᶠ x in 𝓝 (0:E), ∃ j, P x ∧ b.coord j x ≠ 0 := by
    apply h.mono
    intro x hx
    by_contra! he
    have hz : x = 0 := by
      apply b.ext_elem
      intro j
      rw [map_zero]
      exact he j hx
    exact hn (hz ▸ hx)
  obtain ⟨j,hj⟩ := frequently_exists.mp ht
  let L := (b.coord j).toContinuousLinearMap
  have hm : ∃ᶠ x in 𝓝 (0:E), (P x ∧ 0 < L x) ∨ (P x ∧ 0 < (-L) x) := by
    refine hj.mono fun x hx => ?_
    exact (lt_or_gt_of_ne (show L x ≠ 0 from hx.2)).elim
      (fun he => Or.inr ⟨hx.1,neg_pos.mpr he⟩) (fun he => Or.inl ⟨hx.1,he⟩)
  exact (frequently_or_distrib.mp hm).elim (fun h => ⟨L,h⟩) (fun h => ⟨-L,h⟩)

theorem ray (hp : ∀ i, AnalyticAt ℝ (p i) 0) (hr : Function.Injective R)
    (hv : R v = 1) (h : ∃ᶠ x in 𝓝 (0:E), (∀ i, sign (p i x) = k i) ∧ 0 < R x) :
    ∃ γ : ℝ → E, AnalyticAt ℝ γ 0 ∧ γ 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, sign (p i (γ t)) = k i := by
  have ha : AnalyticAt ℝ (fun t : ℝ => t • v) 0 := analyticAt_id.smul analyticAt_const
  have ht : Tendsto R (𝓝 0) (𝓝 0) := R.continuous.tendsto' _ _ (map_zero R)
  refine ⟨fun t => t • v,ha,zero_smul _ _,eventually_all.mpr fun i => ?_⟩
  apply sign_frequent (f := fun t : ℝ => p i (t • v)) ((hp i).comp_of_eq ha (zero_smul _ _))
  apply frequently_nhdsWithin_iff.mpr
  apply ht.frequently
  refine h.mono fun x hx => ⟨?_,hx.2⟩
  have he : R x • v = x := hr (by rw [map_smul,hv,smul_eq_mul,mul_one])
  exact he.symm ▸ hx.1 i

private theorem transverse (hr : ¬Function.Injective R) (hv : R v = 1) :
    ∃ D : E →L[ℝ] ℝ, D v = 0 ∧ ∃ x, D x ≠ 0 := by
  obtain ⟨x,y,hxy,hn⟩ := Function.not_injective_iff.mp hr
  obtain ⟨L,_,hL⟩ := exists_dual_vector'' ℝ (x-y)
  change L (x-y) = ‖x-y‖ at hL
  refine ⟨L - L v • R,?_,x-y,?_⟩
  · rw [sub_apply,smul_apply,hv,smul_eq_mul,mul_one,sub_self]
  rw [sub_apply,smul_apply,map_sub R,hxy,sub_self,smul_zero,sub_zero,hL]
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn)

theorem slope (hp : ∀ i, AnalyticAt ℝ (p i) 0) (hr : ¬Function.Injective R)
    (h : ∃ᶠ x in 𝓝 (0:E), P x ∧ 0 < R x) :
    ∃ (v : E) (L : E →L[ℝ] ℝ), R v = 1 ∧ (∀ i, OnLine (p i) v) ∧
      ∃ᶠ x in 𝓝 (0:E), P x ∧ |R x| < |L (x - R x • v)| := by
  obtain ⟨x,_,hx⟩ := h.exists
  have hR : ∃ x, R x ≠ 0 := ⟨x,hx.ne'⟩
  obtain ⟨v,hv,_,hv'⟩ := choose_direction hp hR hR
  obtain ⟨D,hd,hd'⟩ := transverse hr hv
  obtain ⟨u,hu,hu',hu''⟩ := choose_direction hp hR hd'
  let L := (3 / D u) • D
  have hv₀ : L v = 0 := by simp [L,hd]
  have hu₀ : L u = 3 := by rw [show L u = (3 / D u) * D u by rfl,div_mul_cancel₀ _ hu']
  have hh : ∃ᶠ x in 𝓝 (0:E),
      (P x ∧ |R x| < |L (x - R x • v)|) ∨ (P x ∧ |R x| < |L (x - R x • u)|) := by
    apply h.mono
    rintro x ⟨hp',hx'⟩
    rw [map_sub,map_sub,map_smul,map_smul,hv₀,hu₀,smul_zero,sub_zero,smul_eq_mul,abs_of_pos hx']
    rcases lt_or_ge (R x) |L x| with he|he
    · exact Or.inl ⟨hp',he⟩
    exact Or.inr ⟨hp',(by linarith only [(abs_le.mp he).2,hx'] :
      R x < -(L x-R x*3)).trans_le (neg_le_abs _)⟩
  exact (frequently_or_distrib.mp hh).elim (fun h => ⟨v,L,hv,hv',h⟩)
    (fun h => ⟨u,L,hu,hu'',h⟩)

end UniqueCFT.Rigidity.Curve
end
