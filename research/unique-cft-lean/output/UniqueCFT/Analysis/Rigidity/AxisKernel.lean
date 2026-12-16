module

public import UniqueCFT.Analysis.Rigidity.AxisReduction

/-! The derivative kernel does not grow when one residual coordinate
is eliminated. Local subsets without isolated points retain this
property under the reduced coordinate map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Axis.Reduction

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : E →L[ℝ] E} {a : Axis L} {p : E} {f : E → E} (R : a.Reduction f p)

theorem kernel_le (hd : HasFDerivAt f L p) :
    Module.finrank ℝ (fderiv ℝ R.g (a.drop p)).ker ≤ Module.finrank ℝ L.ker := by
  let J := (a.equivalence.symm : a.Slice × ℝ →L[ℝ] E).comp
    (ContinuousLinearMap.inl ℝ a.Slice ℝ)
  have h₀ : HasFDerivAt (fun y => R.lift (y,0)) J (a.drop p) :=
    R.derivative.hasFDerivAt.comp (f := ContinuousLinearMap.inl ℝ a.Slice ℝ) (a.drop p)
      (ContinuousLinearMap.inl ℝ a.Slice ℝ).hasFDerivAt
  have hf : HasFDerivAt f L (R.lift (a.drop p,0)) := by rw [R.root]; exact hd
  have h₁ : HasFDerivAt R.g (a.drop.comp (L.comp J)) (a.drop p) :=
    a.drop.hasFDerivAt.comp (a.drop p) (hf.comp (f := fun u => R.lift (u,0)) (a.drop p) h₀)
  rw [h₁.fderiv]
  let V := (a.drop.comp (L.comp J)).ker
  have hk (v : V) : J v ∈ L.ker := by
    change L (J v) = 0
    apply a.split.injective
    rw [map_zero]
    have h₂ : a.equivalence (J v) = (v.val,0) := a.equivalence.apply_symm_apply _
    have h₃ := congrArg Prod.snd h₂
    exact Prod.ext v.property h₃
  let i := (J.domRestrict V).codRestrict L.ker hk
  have hi : Function.Injective i := by
    intro u v h
    have he : a.equivalence.symm (u.val,0) = a.equivalence.symm (v.val,0) :=
      congrArg Subtype.val h
    exact Subtype.ext (congrArg Prod.fst (a.equivalence.symm.injective he))
  exact LinearMap.finrank_le_finrank_of_injective (f := i.toLinearMap) hi

theorem subset (hf : AnalyticAt ℝ f p) {A : Set E} (hp : p ∈ A)
    (hz : ∀ x ∈ A, f x = 0) (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ B : Set a.Slice, a.drop p ∈ B ∧
      (∀ u ∈ B, AnalyticAt ℝ R.g u) ∧ (∀ u ∈ B, R.g u = 0) ∧
      (∀ u ∈ B, ∃ᶠ v in 𝓝 u, v ∈ B ∧ v ≠ u) ∧
      ∀ u ∈ B, LocalContraction (fun v => ‖R.g (u+v)‖) →
        ∃ x ∈ A, LocalContraction (fun y => ‖f (x+y)‖) := by
  obtain ⟨U,hU,ho,hp'⟩ := eventually_nhds_iff.mp (R.pull hf)
  let B := a.drop '' (A ∩ U)
  refine ⟨B,⟨p,⟨hp,hp'⟩,rfl⟩,?_,?_,?_,?_⟩
  · rintro _ ⟨x,⟨hx,hu⟩,rfl⟩
    exact (hU _ hu (hz _ hx)).2.2.1
  · rintro _ ⟨x,⟨hx,hu⟩,rfl⟩
    exact (hU _ hu (hz _ hx)).2.1
  · rintro _ ⟨x,⟨hx,hu⟩,rfl⟩
    apply (a.drop.continuous.tendsto x).frequently
    apply ((hne x hx).and_eventually (ho.eventually_mem hu)).mono
    rintro y ⟨⟨hy,hne⟩,hv⟩
    refine ⟨⟨y,⟨hy,hv⟩,rfl⟩,?_⟩
    intro he
    have h₁ := (hU y hv (hz y hy)).1
    have h₂ := (hU x hu (hz x hx)).1
    rw [he,h₂] at h₁
    exact hne h₁.symm
  · rintro _ ⟨x,⟨hx,hu⟩,rfl⟩ hc
    exact ⟨x,hx,(hU _ hu (hz _ hx)).2.2.2 hc⟩

end UniqueCFT.Rigidity.Axis.Reduction
end
