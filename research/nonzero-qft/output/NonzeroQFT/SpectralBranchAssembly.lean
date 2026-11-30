module

public import NonzeroQFT.SpectralBranch
public import NonzeroQFT.SpectralWedge
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Assembling two time-slice continuations against a common real Fourier trace. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NonzeroQFT

/-- Data for the branch through one native normal, with uniform bounds in the
real transverse momentum. The measure's first label has been reflected. -/
structure SpectralSliceData (κ : Type*) [Fintype κ] {P ι : Type*}
    (h : P → ℝ → ι → ι → ℂ) (m : ℝ) where
  A : ℝ
  K : ℝ
  M : ℝ
  delay_nonneg : 0 ≤ A
  coeff_nonneg : 0 ≤ K
  mass_nonneg : 0 ≤ M
  σ : ι → ι
  involutive : Function.Involutive σ
  c : κ → ℂ
  ρ : P → ι → ι → κ → FiniteMeasure ℝ
  energy_ge : ∀ p i j k, ∀ᵐ E ∂(ρ p i j k).toMeasure, m ≤ E
  reflection : ∀ p t i j, h p (-t) i j = h p t (σ i) (σ j)
  laplace : ∀ p (t : ℝ), 0 ≤ t → ∀ i j,
    h p (A + t) i j = ∑ k, c k * spectralBranchLaplace (ρ p (σ i) j k) t
  integrable : ∀ p i j, Integrable (fun t => h p t i j) volume
  central_bound : ∀ p i j t, t ∈ Icc (-A) A → ‖h p t i j‖ ≤ K
  mass_bound : ∀ p i j, spectralBranchMass c (ρ p i j) ≤ M

namespace SpectralSliceData

variable {P ι κ : Type*} [Fintype κ] {h : P → ℝ → ι → ι → ℂ} {m : ℝ}

/-- Analytic continuation along the chosen normal, for fixed transverse momentum. -/
def branch (B : SpectralSliceData κ h m) (q : ℂ) (p : P) (i j : ι) : ℂ :=
  spectralBranch B.A B.σ (h p) B.c (B.ρ p) q i j

theorem branch_eq_fourier (B : SpectralSliceData κ h m) (hm : 0 < m)
    (q : ℝ) (p : P) (i j : ι) :
    B.branch q p i j = spectralBranchFourier (h p) q i j := by
  apply spectralBranch_eq_fourier B.delay_nonneg B.involutive hm (B.energy_ge p)
    (B.reflection p) (B.laplace p)
  have hphase : Continuous (spectralBranchPhase (q : ℂ)) := by
    unfold spectralBranchPhase
    fun_prop
  exact (B.integrable p i j).bdd_mul (c := 1) hphase.aestronglyMeasurable
    (ae_of_all _ fun _ => by simp [norm_spectralBranchPhase])

theorem differentiableOn_branch (B : SpectralSliceData κ h m) (p : P) (i j : ι) :
    DifferentiableOn ℂ (fun q => B.branch q p i j) {q : ℂ | q.re ≠ 0} :=
  differentiableOn_spectralBranch B.delay_nonneg B.σ B.c (B.ρ p) i j (B.integrable p i j).integrableOn

/-- A single nonnegative constant for the whole transverse family of both branches. -/
def boundConstant (B : SpectralSliceData κ h m) : ℝ := 2 * B.A * B.K + 2 * B.M

theorem boundConstant_nonneg (B : SpectralSliceData κ h m) : 0 ≤ B.boundConstant := by
  unfold boundConstant
  positivity [B.delay_nonneg, B.coeff_nonneg, B.mass_nonneg]

theorem norm_branch_le (B : SpectralSliceData κ h m) (q : ℂ) (hq : q.re ≠ 0) (p : P) (i j : ι) :
    ‖B.branch q p i j‖ ≤ B.boundConstant * Real.exp (B.A * |q.im|) * (1 + |q.re|⁻¹) :=
  norm_spectralBranch_le B.delay_nonneg B.coeff_nonneg B.mass_nonneg B.σ B.c (B.ρ p)
    i j (fun t ht => B.central_bound p i j t ht) (B.mass_bound p _ _) (B.mass_bound p _ _) q hq

/-- The same estimate in the maximum-entry norm of the finite matrix. -/
theorem norm_branch_matrix_le [Fintype ι] (B : SpectralSliceData κ h m)
    (q : ℂ) (hq : q.re ≠ 0) (p : P) :
    ‖B.branch q p‖ ≤ B.boundConstant * Real.exp (B.A * |q.im|) * (1 + |q.re|⁻¹) := by
  have hbound : 0 ≤ B.boundConstant * Real.exp (B.A * |q.im|) * (1 + |q.re|⁻¹) := by
    positivity [B.boundConstant_nonneg]
  exact (pi_norm_le_iff_of_nonneg hbound).2 fun i =>
    (pi_norm_le_iff_of_nonneg hbound).2 fun j => B.norm_branch_le q hq p i j

end SpectralSliceData

theorem spectralBranch_bound_mono {A A' C C' : ℝ} (hA : A ≤ A')
    (hC : C ≤ C') (hC' : 0 ≤ C') (q : ℂ) :
    C * Real.exp (A * |q.im|) * (1 + |q.re|⁻¹) ≤
      C' * Real.exp (A' * |q.im|) * (1 + |q.re|⁻¹) :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul hC (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (abs_nonneg _)))
      (Real.exp_nonneg _) hC') (by positivity)

/-- The normal directions may have different support delays and uniform bounds.
Agreement of their ordinary Fourier integrals supplies a common trace for the wedge. -/
def separateMomentumBranches_of_spectralSlices {P Q ι κ δ : Type*} [Fintype κ] [Fintype δ]
    {h₁ : P → ℝ → ι → ι → ℂ} {h₂ : Q → ℝ → ι → ι → ℂ} {m : ℝ} (hm : 0 < m)
    (B₁ : SpectralSliceData κ h₁ m) (B₂ : SpectralSliceData δ h₂ m)
    (s : ℝ) (hs : |s| = 1)
    (p₁ : ℝ → P) (p₂ : ℝ → Q) (i j : ι) {f : ℝ × ℝ → ℂ}
    (hf : Continuous f)
    (ht₁ : ∀ (x y : ℝ), spectralBranchFourier (h₁ (p₁ y)) (s * x) i j = f (x, y))
    (ht₂ : ∀ (x y : ℝ), spectralBranchFourier (h₂ (p₂ x)) (s * y) i j = f (x, y)) :
    SpectralWedge.SeparateMomentumBranches f := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hmap : MapsTo (fun q : ℂ => (s : ℂ) * q) {q : ℂ | 0 < q.re} {q : ℂ | q.re ≠ 0} := by
    intro q hq
    change ((s : ℂ) * q).re ≠ 0
    rw [Complex.re_ofReal_mul]
    exact mul_ne_zero hs0 (ne_of_gt hq)
  have hd : DifferentiableOn ℂ (fun q : ℂ => (s : ℂ) * q) {q : ℂ | 0 < q.re} := by
    fun_prop
  have hre (q : ℂ) : |((s : ℂ) * q).re| = |q.re| := by
    rw [Complex.re_ofReal_mul, abs_mul, hs, one_mul]
  have him (q : ℂ) : |((s : ℂ) * q).im| = |q.im| := by
    rw [Complex.im_ofReal_mul, abs_mul, hs, one_mul]
  refine {
    fstBranch := fun q y => B₁.branch ((s : ℂ) * q) (p₁ y) i j
    sndBranch := fun q x => B₂.branch ((s : ℂ) * q) (p₂ x) i j
    realTraceContinuous := hf.comp
      ((Real.continuous_exp.comp continuous_fst).prodMk (Real.continuous_exp.comp continuous_snd))
    fstTrace := fun x y _ _ => by
      rw [← Complex.ofReal_mul, B₁.branch_eq_fourier hm, ht₁ x y]
    sndTrace := fun x y _ _ => by
      rw [← Complex.ofReal_mul, B₂.branch_eq_fourier hm, ht₂ x y]
    fstHolomorphic := fun y => (B₁.differentiableOn_branch (p₁ y) i j).comp hd hmap
    sndHolomorphic := fun x => (B₂.differentiableOn_branch (p₂ x) i j).comp hd hmap
    A := max B₁.A B₂.A
    C := max B₁.boundConstant B₂.boundConstant
    A_nonneg := B₁.delay_nonneg.trans (le_max_left _ _)
    C_nonneg := B₁.boundConstant_nonneg.trans (le_max_left _ _)
    fstBound := ?_
    sndBound := ?_
  }
  · intro q y hq
    have hb := B₁.norm_branch_le ((s : ℂ) * q) (hmap hq) (p₁ y) i j
    rw [hre, him] at hb
    exact hb.trans (spectralBranch_bound_mono (le_max_left _ _) (le_max_left _ _)
      (B₁.boundConstant_nonneg.trans (le_max_left _ _)) q)
  · intro q x hq
    have hb := B₂.norm_branch_le ((s : ℂ) * q) (hmap hq) (p₂ x) i j
    rw [hre, him] at hb
    exact hb.trans (spectralBranch_bound_mono (le_max_right _ _) (le_max_right _ _)
      (B₁.boundConstant_nonneg.trans (le_max_left _ _)) q)

/-- The two families of one-time transforms extend their common entrywise real trace to (A12). -/
theorem exists_wedge_of_spectralSlices {P Q ι κ δ : Type*} [Fintype κ] [Fintype δ]
    {h₁ : P → ℝ → ι → ι → ℂ} {h₂ : Q → ℝ → ι → ι → ℂ} {m : ℝ} (hm : 0 < m)
    (B₁ : SpectralSliceData κ h₁ m) (B₂ : SpectralSliceData δ h₂ m)
    (s : ℝ) (hs : |s| = 1)
    (p₁ : ℝ → P) (p₂ : ℝ → Q) {f : ℝ × ℝ → ι → ι → ℂ}
    (hf : ∀ i j, Continuous (fun p => f p i j))
    (ht₁ : ∀ (x y : ℝ) i j, spectralBranchFourier (h₁ (p₁ y)) (s * x) i j = f (x, y) i j)
    (ht₂ : ∀ (x y : ℝ) i j, spectralBranchFourier (h₂ (p₂ x)) (s * y) i j = f (x, y) i j) :
    ∃ F : (ℂ × ℂ) → ι → ι → ℂ,
      (∀ i j, DifferentiableOn ℂ (fun q => F q i j) spectralFrequencyWedge) ∧
      ∀ (x y : ℝ), 0 < x → 0 < y → ∀ i j, F (x, y) i j = f (x, y) i j := by
  have h (i j : ι) := (separateMomentumBranches_of_spectralSlices hm B₁ B₂ s hs p₁ p₂ i j
    (hf i j) (fun x y => ht₁ x y i j) (fun x y => ht₂ x y i j)).exists_holomorphic
  choose F hd ht using h
  exact ⟨fun q i j => F i j q, hd, fun x y hx hy i j => ht i j x y hx hy⟩

end NonzeroQFT
