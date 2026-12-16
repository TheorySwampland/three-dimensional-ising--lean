module

public import UniqueCFT.Entropy.Kosaki.Localization

/-! Recover the continuum inner trials from strongly approximating real
and imaginary matrix words in the two-copy realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open ContinuousLinearMap Filter Fiber Mutual PulseWord.Algebra
open scoped RealInnerProductSpace Topology

variable {U V B C R : ℕ → Type*}
    [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    [∀ n, Fintype (B n)] [∀ n, Fintype (C n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (B n)] [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ρ T : ∀ n, Matrix (U n × V n) (U n × V n) ℝ}
    {M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n)}
    {S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop}
    {x : E →L[ℝ] E} {v : E} {d a : ℝ}

/-- A real test, its adjoint, and the joint-state evaluation of its
square. The product-state square is read directly on the vacuum. -/
structure StrongSquare (M : ∀ n, TwoCopy (ρ n) (B n) (C n) (R n))
    (S : (∀ n, DoubleSpace (U n) (V n) (B n) (C n)) → E → Prop)
    (T : ∀ n, Matrix (U n × V n) (U n × V n) ℝ) (x : E →L[ℝ] E) (d : ℝ) : Prop where
  strong : StrongAction S (fun n => act (B n × C n) (T n)) x
  strongAdjoint : StrongAction S (fun n => adjoint (act (B n × C n) (T n))) (adjoint x)
  recover : DensityRecovery M S ((adjoint x).comp x) d

theorem StrongSquare.linear (h : StrongSquare M S T x d)
    (hρ : ∀ n, (ρ n).trace = 1)
    (hs : ∀ u w b c, S u b → S w c → Tendsto (fun n => ⟪u n, w n⟫) atTop (𝓝 ⟪b, c⟫))
    (ha : DensityRecovery M S x a) :
    Tendsto (fun n => (ρ n * T n).trace) atTop (𝓝 a) := by
  have hh := (ha.gram (preservesBoundary_act T)).tendsto (fun n => (M n).nonneg)
    (fun n => ((M n).energy_joint.trans (hρ n)).le) (h.strong.weak hs)
  exact hh.congr fun n => ((M n).linear (T n)).symm

theorem StrongSquare.domain (h : StrongSquare M S T x d)
    (hρ : ∀ n, (ρ n).trace = 1)
    (hs : ∀ u w b c, S u b → S w c → Tendsto (fun n => ⟪u n, w n⟫) atTop (𝓝 ⟪b, c⟫)) :
    Tendsto (fun n => domainPair (ρ n) (T n) (T n)) atTop (𝓝 d) := by
  have hb := preservesBoundary_act (B := B) (C := C) T
  have hh := (h.recover.gram (hb.adjoint_left hb)).tendsto (fun n => (M n).nonneg)
    (fun n => ((M n).energy_joint.trans (hρ n)).le) ((h.strong.weak hs).adjoint_left h.strong)
  exact hh.congr fun n => ((M n).domain (T n)).symm

omit [∀ n, DecidableEq (B n)] in
theorem StrongSquare.range (h : StrongSquare M S T x d)
    (hs : ∀ u w b c, S u b → S w c → Tendsto (fun n => ⟪u n, w n⟫) atTop (𝓝 ⟪b, c⟫))
    (hv : S (fun n => (M n).vacuum) v) :
    Tendsto (fun n => rangePair (product (ρ n)) (T n) (T n)) atTop (𝓝 (‖adjoint x v‖ ^ 2)) := by
  have hu := h.strongAdjoint.act _ _ hv
  have hh := hs _ _ _ _ hu hu
  simp only [real_inner_self_eq_norm_sq] at hh
  exact hh.congr fun n => ((M n).range (T n)).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q : VonNeumannAlgebra H}

/-- Each complex test can be recovered by two real words. It suffices
to match the sum of their squares and the real linear term. -/
theorem InnerTrials.of_twoCopy
    (hρ : ∀ n, (ρ n).trace = 1)
    (hs : ∀ u w b c, S u b → S w c → Tendsto (fun n => ⟪u n, w n⟫) atTop (𝓝 ⟪b, c⟫))
    (hv : S (fun n => (M n).vacuum) v)
    (h : ∀ u : Trial P Q, ∃ (Y Z : ∀ n, Matrix (U n × V n) (U n × V n) ℝ)
      (y z : E →L[ℝ] E) (d e : ℝ), StrongSquare M S Y y d ∧ StrongSquare M S Z z e ∧
      DensityRecovery M S y (inner ℂ Ω (u.joint Ω)).re ∧ d + e = ‖u.joint Ω‖ ^ 2 ∧
        ‖adjoint y v‖ ^ 2 + ‖adjoint z v‖ ^ 2 = ‖u.reference Ω‖ ^ 2) :
    InnerTrials ρ Ω P Q := by
  intro u
  obtain ⟨Y, Z, y, z, d, e, hy, hz, hl, hd, hw⟩ := h u
  refine ⟨Y, Z, hy.linear hρ hs hl, ?_, ?_⟩
  · rw [← hd]
    exact (hy.domain hρ hs).add (hz.domain hρ hs)
  · rw [← hw]
    exact (hy.range hs hv).add (hz.range hs hv)

end UniqueCFT.Entropy.Kosaki
end
