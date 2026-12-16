module

public import UniqueCFT.Entropy.Planar.Transport

/-! Rigid changes of coordinates carry the actual update projections
and the algebras of compactly contained reference windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Geometry.Wedge PulseWord.Algebra Set

private theorem projection_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q : Op H} (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hf : ∀ x, P x = x ↔ Q x = x) : P = Q := by
  have h₁ : P * Q = Q := ContinuousLinearMap.ext fun x =>
    (hf _).mpr (DFunLike.congr_fun hq.isIdempotentElem.eq x)
  have h₂ : Q * P = P := ContinuousLinearMap.ext fun x =>
    (hf _).mp (DFunLike.congr_fun hp.isIdempotentElem.eq x)
  have h₃ := congrArg star h₁
  rwa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, h₂] at h₃

private theorem conjugate_projection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (u : Motion H) {P Q : Op H} (hp : IsStarProjection P) (hq : IsStarProjection Q)
    (hf : ∀ x, P x = x ↔ Q (u x) = u x) : u.conjStarAlgEquiv P = Q := by
  have hu : IsStarProjection (u.conjStarAlgEquiv P) := by
    rw [isStarProjection_iff', ← map_mul, hp.isIdempotentElem.eq, ← map_star,
      hp.isSelfAdjoint.star_eq]
    exact ⟨rfl, rfl⟩
  apply projection_eq hu hq
  intro y
  obtain ⟨x, rfl⟩ := u.surjective y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, u.symm_apply_apply, u.injective.eq_iff]
  exact hf x

namespace Transport

variable {α : Type*} {m n v n' v' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)]
    {φ : α ≃ᵐ α} {q q' : α → ℝ} (h : Transport m μ φ)
    (c : Correction m n μ q) (d : Correction m n' μ q')

theorem update_fixed (hn : Measurable[n', n] φ) (he : q ∘ φ =ᵐ[μ] q')
    {x : Space m μ} (hx : c.op x = x) : d.op (h.motion x) = h.motion x := by
  apply (d.fixed _).mpr
  refine (h.adapted hn ((c.fixed x).mp hx)).congr ?_
  filter_upwards [he, h.motion_ae x] with ω hq hx'
  simp only [Function.comp_apply] at hq hx' ⊢
  rw [hq, hx']

omit [Fact (m ≤ m₀)] [IsFiniteMeasure μ] in
include h in
theorem inverse_weight (he : q ∘ φ =ᵐ[μ] q') :
    q' ∘ φ.symm =ᵐ[μ] q := by
  filter_upwards [h.symm.preserving.quasiMeasurePreserving.ae_eq_comp he] with ω hω
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hω.symm

theorem conjugate_update (hn : Measurable[n', n] φ) (hn' : Measurable[n, n'] φ.symm)
    (he : q ∘ φ =ᵐ[μ] q') : h.motion.conjStarAlgEquiv c.op = d.op := by
  apply conjugate_projection h.motion c.starProjection d.starProjection
  intro x
  refine ⟨h.update_fixed c d hn he, fun hx => ?_⟩
  have hs := h.symm.update_fixed d c hn' (h.inverse_weight he) hx
  rwa [h.motion_symm, h.motion.symm_apply_apply] at hs

theorem conjugate_stage_le (hv : Measurable[v', v] φ)
    (hn : Measurable[n', n] φ) (hn' : Measurable[n, n'] φ.symm) (he : q ∘ φ =ᵐ[μ] q') :
    conjugate h.motion (c.stage v) ≤ d.stage v' := by
  rw [conjugate_le, Correction.stage_le]
  constructor
  · apply mem_conjugate.mpr
    change h.motion.conjStarAlgEquiv c.op ∈ d.stage v'
    rw [h.conjugate_update c d hn hn' he]
    exact d.mem_stage
  · intro x hx
    apply mem_conjugate.mpr
    exact d.reading_mem (h.reading hv hx)

theorem conjugate_stage (hv : Measurable[v', v] φ) (hv' : Measurable[v, v'] φ.symm)
    (hn : Measurable[n', n] φ) (hn' : Measurable[n, n'] φ.symm) (he : q ∘ φ =ᵐ[μ] q') :
    d.stage v' = conjugate h.motion (c.stage v) := by
  refine le_antisymm ?_ (h.conjugate_stage_le c d hv hn hn' he)
  have hs := h.symm.conjugate_stage_le d c hv' hn' hn (h.inverse_weight he)
  rw [h.motion_symm, conjugate_le] at hs
  exact hs

end Transport
end UniqueCFT.Entropy.Planar
end
