module

public import UniqueCFT.Conformal.Pressure.Upper.Drop

/-!
# Ordered entropy drops from one pair of chord estimates

A smaller algebra starts after the translated larger algebra. The lower
bound at the first endpoint and upper bound at the second use nested
purification sets. An initial positive translation allows passage to the
limit using domination on only the translated algebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.HST

open Diamond.Domain Geometry.Wedge Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω ψ : H}
    {U : Flow (Motion H)} {A : TubeAxis H} {s : ℝ}

theorem ordered_finite (h : HST M Ω U A) (k : HST N Ω U A)
    (hle : N ≤ conjugate (U 1) M) (hψ : ‖ψ‖ = 1) (he : cost A ψ ≠ ⊤)
    (hm : FiniteD M Ω ψ) (hm' : FiniteD M.commutant Ω ψ) :
    D N Ω ψ - D (conjugate (U 1) N) Ω ψ ≤ D M Ω ψ - D (conjugate (U 1) M) Ω ψ := by
  have hp := FiniteD.mono hm h.unit hψ (h.half 1 zero_le_one)
  have hn := FiniteD.mono hp h.unit hψ hle
  have h₁ := h.minimum_le_drop hψ he hm' one_pos hp
  have h₂ := k.drop_le_minimum hψ hn one_pos
  have h₃ := minimum_mono ψ A hle
  rw [div_one] at h₁ h₂
  exact (ENNReal.ofReal_le_ofReal_iff
    (sub_nonneg.mpr (FiniteD.le hm hp (h.half 1 zero_le_one)))).mp
    (h₂.trans (h₃.trans h₁))

theorem ordered_shifted (h : HST M Ω U A) (k : HST N Ω U A)
    (hle : N ≤ conjugate (U 1) M) (hs : 0 < s)
    {v : ℕ → H}
    (hv : ∀ n, ‖v n‖ = 1 ∧ cost A (v n) ≠ ⊤ ∧ FiniteD M.commutant Ω (v n) ∧
      FiniteD (conjugate (U s) M) Ω (v n))
    (hl : ∀ B ≤ conjugate (U s) M, Tendsto (fun n => D B Ω (v n)) atTop (𝓝 (D B Ω ψ))) :
    D (conjugate (U s) N) Ω ψ - D (conjugate (U 1) (conjugate (U s) N)) Ω ψ ≤
      D (conjugate (U s) M) Ω ψ - D (conjugate (U 1) (conjugate (U s) M)) Ω ψ := by
  have hn : conjugate (U s) N ≤ conjugate (U 1) (conjugate (U s) M) := by
    rw [← conjugate_mul, (U.commute 1 s).eq, conjugate_mul]
    exact conjugate_mono _ hle
  have hx := (h.cut s).half 1 zero_le_one
  have hy := hn.trans hx
  apply le_of_tendsto_of_tendsto
    ((hl _ hy).sub (hl _ (((k.cut s).half 1 zero_le_one).trans hy)))
    ((hl _ le_rfl).sub (hl _ hx))
  refine Eventually.of_forall fun n => ?_
  obtain ⟨hu,he,hc,hp⟩ := hv n
  exact (h.cut s).ordered_finite (k.cut s) hn hu he hp
    (h.sum_rule_of_outer hu he hc hs hp).2.1

end UniqueCFT.Entropy.Pressure.HST
end
