module

public import NonzeroQFT.SpectralWedgeChart
public import NonzeroQFT.SpectralDisk

/-!
# Joint continuation from the two coordinate branches

In §3.3 of the rotation audit the two independent right-half-plane branches arise
from (A8). They have a common real Fourier transform and obey (A9) uniformly in the
unshifted momentum. The theorem below applies entrywise to the regularized matrix.
-/

@[expose] public section
noncomputable section

namespace NonzeroQFT.SpectralWedge

open Complex MeasureTheory

/-- A pair of right-half-plane continuations of a common real datum with the
uniform estimate (A9). The branch functions take the continued momentum first. -/
structure SeparateMomentumBranches (f : ℝ × ℝ → ℂ) where
  fstBranch : ℂ → ℝ → ℂ
  sndBranch : ℂ → ℝ → ℂ
  realTraceContinuous : Continuous (fun p : ℝ × ℝ => f (Real.exp p.1, Real.exp p.2))
  fstTrace : ∀ x y : ℝ, 0 < x → 0 < y → fstBranch x y = f (x, y)
  sndTrace : ∀ x y : ℝ, 0 < x → 0 < y → sndBranch y x = f (x, y)
  fstHolomorphic : ∀ p, DifferentiableOn ℂ (fun q => fstBranch q p) {q : ℂ | 0 < q.re}
  sndHolomorphic : ∀ p, DifferentiableOn ℂ (fun q => sndBranch q p) {q : ℂ | 0 < q.re}
  A : ℝ
  C : ℝ
  A_nonneg : 0 ≤ A
  C_nonneg : 0 ≤ C
  fstBound : ∀ q p, 0 < q.re → ‖fstBranch q p‖ ≤ C * Real.exp (A * |q.im|) * (1 + |q.re|⁻¹)
  sndBound : ∀ q p, 0 < q.re → ‖sndBranch q p‖ ≤ C * Real.exp (A * |q.im|) * (1 + |q.re|⁻¹)

private def dampedBranch (L : ℝ) (F : ℂ → ℝ → ℂ) (z : ℂ) (p : ℝ) : ℂ :=
  spectralWedgeDamping L z p * F (Complex.exp z) (Real.exp p)

private def dampedTrace (L : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  spectralWedgeDamping L p.1 p.2 * f (Real.exp p.1, Real.exp p.2)

private theorem dampedTrace_continuous {f : ℝ × ℝ → ℂ} (B : SeparateMomentumBranches f) (L : ℝ) :
    Continuous (dampedTrace L f) := by
  have hd := (differentiable_spectralWedgeDamping L).continuous.comp
    ((Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd))
  exact hd.mul B.realTraceContinuous

private theorem dampedTrace_fst {f : ℝ × ℝ → ℂ} (B : SeparateMomentumBranches f) (L x y : ℝ) :
    dampedBranch L B.fstBranch x y = dampedTrace L f (x,y) := by
  unfold dampedBranch dampedTrace
  rw [← Complex.ofReal_exp, B.fstTrace _ _ (Real.exp_pos _) (Real.exp_pos _)]

private theorem dampedTrace_snd {f : ℝ × ℝ → ℂ} (B : SeparateMomentumBranches f) (L x y : ℝ) :
    dampedBranch L B.sndBranch y x = dampedTrace L f (x,y) := by
  unfold dampedBranch dampedTrace
  rw [← Complex.ofReal_exp, B.sndTrace _ _ (Real.exp_pos _) (Real.exp_pos _),
    spectralWedgeDamping_swap]

/-- The regularized Fourier transform extends jointly to (A12) from (A9) on its
two separately continued momentum coordinates. -/
theorem SeparateMomentumBranches.exists_holomorphic {f : ℝ × ℝ → ℂ}
    (B : SeparateMomentumBranches f) :
    ∃ G : ℂ × ℂ → ℂ, DifferentiableOn ℂ G spectralFrequencyWedge ∧
      ∀ x y : ℝ, 0 < x → 0 < y → G (x,y) = f (x,y) := by
  apply exists_momentumWedge_of_subwidths _ (by positivity)
  intro β hβ hβπ
  obtain ⟨α, hβα, hαπ⟩ := exists_between hβπ
  let L := B.A * Real.tan α
  let K := spectralWedgeGaussianConstant B.C α
  have hα := hβ.trans hβα
  have hd₁ := differentiableOn_spectralWedgeDamping_mul B.fstHolomorphic L
  have hd₂ := differentiableOn_spectralWedgeDamping_mul B.sndHolomorphic L
  have hb₁ (x y t : ℝ) (ht : |t| ≤ α) :
      ‖dampedBranch L B.fstBranch (x + t * I) y‖ ≤ K * spectralWedgeGaussian (x,y) :=
    norm_spectralWedgeDamping_mul_le B.A_nonneg B.C_nonneg hα.le hαπ le_rfl B.fstBound x y ht
  have hb₂ (x y t : ℝ) (ht : |t| ≤ α) :
      ‖dampedBranch L B.sndBranch (x + t * I) y‖ ≤ K * spectralWedgeGaussian (x,y) :=
    norm_spectralWedgeDamping_mul_le B.A_nonneg B.C_nonneg hα.le hαπ le_rfl B.sndBound x y ht
  obtain ⟨H, hH, htrace⟩ := exists_logDiamond_of_gaussian_branches hβ hβα hαπ
    (dampedTrace_continuous B L) (dampedTrace_fst B L) (dampedTrace_snd B L) hd₁ hd₂ hb₁ hb₂
  refine ⟨fun z : ℂ × ℂ => H z / spectralWedgeDamping L z.1 z.2,
    ?_, ?_⟩
  · simp only [div_eq_mul_inv]
    exact hH.mul ((differentiable_spectralWedgeDamping L).differentiableOn.inv
      (fun z _ => spectralWedgeDamping_ne_zero L z.1 z.2))
  · intro x y
    change H ((x : ℂ), (y : ℂ)) / spectralWedgeDamping L x y = _
    rw [htrace]
    change spectralWedgeDamping L x y * _ / spectralWedgeDamping L x y = _
    field_simp [spectralWedgeDamping_ne_zero]

end NonzeroQFT.SpectralWedge
end
