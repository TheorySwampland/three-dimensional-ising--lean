module

public import UniqueCFT.Entropy.Planar.Nested.Mean

/-! A common reference weight implies commutation of the two updates.
Compressing the other window leaves a reading of the common exterior,
so it preserves every mixed indicator in the first corrected exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter
variable {α : Type*} {m e v' n n' r' : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] [Fact (m ≤ m₀)]
    {q q' : α → ℝ}

private theorem commute_of_fixes {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {P Q : L →L[ℂ] L} (hp : IsStarProjection P) (hq : IsSelfAdjoint Q)
    (h : ∀ x, P x = x → P (Q x) = Q x) : Commute P Q := by
  have h₁ : P * Q * P = Q * P := by
    apply ContinuousLinearMap.ext
    intro x
    exact h (P x) (congrArg (fun T : L →L[ℂ] L => T x) hp.isIdempotentElem)
  have h₂ := congrArg star h₁
  rw [star_mul,star_mul,star_mul,hp.isSelfAdjoint.star_eq,hq.star_eq,← mul_assoc,h₁] at h₂
  exact h₂.symm

theorem Correction.commute_of_ratio (c : Correction m n μ q) (d : Correction m n' μ q')
    (h' : Reference μ v' n' r' q') (ht : JointEvents μ n e v')
    (hv' : v' ≤ n) (hr' : r' ≤ e) (he : e ≤ n) (he' : e ≤ n')
    (hratio : q * μ[q'|n] =ᵐ[μ] q' * μ[q|n']) : Commute c.op d.op := by
  apply commute_of_fixes c.starProjection d.selfAdjoint
  intro x hx
  obtain ⟨y,hy,rfl⟩ := c.common_range d hx
  have hkill : (c.op * d.op * c.common d - d.op * c.common d) y = 0 := by
    apply ht.operator_zero_readings c.sub he hv' _ hy
    intro z hz D hD
    obtain ⟨f,hf,hv,rfl⟩ := hD
    let P := ((hf.cond r').mono ((hr'.trans he').trans d.sub)).op
    let w := c.common d z
    have hw : c.op w = w := c.common_fixes d (hz.mono he)
    have hw' : d.op w = w := by
      unfold w
      rw [c.common_eq d hratio]
      exact d.common_fixes c (hz.mono he')
    have hp : Commute P c.op := c.commutes_reading _ ((hf.cond r').measurable.mono (hr'.trans he))
    have h₁ : c.common d (hf.op z) = hf.op w :=
      congrArg (fun a : Op (Space m μ) => a z) (c.common_commute d hf).eq.symm
    have h₂ : d.op (hf.op w) = P w := by
      have hc : d.op (hf.op (d.op w)) = P (d.op w) :=
        congrArg (fun a : Op (Space m μ) => a w) (d.compress h' (hr'.trans he') hf hv)
      rwa [hw'] at hc
    change c.op (d.op (c.common d (hf.op z))) - d.op (c.common d (hf.op z)) = 0
    rw [h₁,h₂,sub_eq_zero]
    exact (congrArg (fun a : Op (Space m μ) => a w) hp.eq.symm).trans (congrArg P hw)
  exact sub_eq_zero.mp hkill

end UniqueCFT.Entropy.Planar
end
