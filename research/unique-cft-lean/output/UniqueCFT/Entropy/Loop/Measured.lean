module

public import UniqueCFT.Entropy.Loop.Deficit
public import UniqueCFT.Entropy.Loop.Sample

/-! Construction of the complete zero-length sweep reading. Its cap
pressure and all angular integrability proofs are defined using the
original lattice entropy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Geometry MeasureTheory Real Set Filter

variable {S : Finset Site → ℝ} {N R r M β : ℝ}

/-- Lattice measurement at positive physical radii R,r and scale N. -/
def measureLoop (h : StripEntropy S M) (g : Gap (N * R + N * r) (N * r)) : LoopSweep ℂ where
  entropy := actual S g
  N := N
  R := R
  r := r
  τ := stripCeiling S / 2
  h := rootMean S (N * r)
  pressure := capPressure h.site (N * R + N * r) (N * r)
  regular := actual_regular h.site g
  derivative := derivative g h.submod h.translate h.site

theorem Gap.scaled {N R r : ℝ} (hn : 0 < N) (hr : 0 < r) (hl : r ≤ 2 * R) :
    Gap (N * R + N * r) (N * r) :=
  ⟨mul_pos hn hr, by linarith only [mul_le_mul_of_nonneg_left hl hn.le]⟩

/-- Finite product integral on any compact angular rectangle. -/
theorem rectangle_integrable {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f))
    {C : ℝ} (hb : ∀ θ φ, |f θ φ| ≤ C) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun θ => ∫ φ in a..b, f θ φ)
      volume (3 * angleWidth) (4 * angleWidth) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [angleWidth_pos])]
  simp only [intervalIntegral.integral_of_le hab]
  have hi : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc (3 * angleWidth) (4 * angleWidth))).prod
        (volume.restrict (Ioc a b))) :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb p.1 p.2)
  exact hi.integral_prod_left

theorem measureLoop_measurable (h : StripEntropy S M) (g : Gap (N * R + N * r) (N * r)) :
    Measurable (fun p : ℝ × ℝ => ((measureLoop h g).cap p.1).density p.2) := by
  have hf := measurable_angular S (N * R + N * r) (N * r)
  exact (measurable_sin.comp measurable_snd).mul
    (measurable_const.mul (measurable_const.sub hf))

theorem measureLoop_bound (h : StripEntropy S M) (g : Gap (N * R + N * r) (N * r))
    (θ φ : ℝ) :
    |((measureLoop h g).cap θ).density φ| ≤ |N ^ 2 * r| * (M + M) := by
  change |sin φ * (N ^ 2 * r * (rootMean S (N*r) - angular S (N*R+N*r) (N*r) θ φ))| ≤ _
  rw [abs_mul, abs_mul]
  apply (mul_le_of_le_one_left
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_sin_le_one φ)).trans
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (rootMean_abs_le h.site _) (angular_bound h.site _ _ _ _))) (abs_nonneg _)

theorem measureLoop_admissible (h : StripEntropy S M) (g : Gap (N * R + N * r) (N * r))
    (hb : 0 ≤ β) (hu : β ≤ π) : (measureLoop h g).Admissible β := by
  have hi {a b : ℝ} (hab : a ≤ b) := rectangle_integrable
    (f := fun θ φ => ((measureLoop h g).cap θ).density φ)
    (measureLoop_measurable h g) (measureLoop_bound h g) hab
  refine ⟨hb, hu, hi (by linarith), ?_, hi (by linarith)⟩
  simp_rw [Cap.lower_eq]
  exact hi (by linarith)

/-- The lower comparison with the active tangent disk has the correct
sign on the whole sector, including the extreme cap angles. -/
theorem measureLoop_positive (h : StripEntropy S M) (g : Gap (N * R + N * r) (N * r))
    (hr : 0 < r) (θ : ℝ) (hθ : θ ∈ Icc (3 * angleWidth) (4 * angleWidth)) :
    ((measureLoop h g).cap θ).Positive := by
  intro φ hφ
  have ht : θ ∈ Icc 0 (π/2) := by
    unfold angleWidth at hθ
    exact ⟨by linarith [hθ.1, pi_pos], by linarith [hθ.2]⟩
  exact mul_nonneg (mul_nonneg (sq_nonneg N) hr.le) (g.deficit h.submod h.site ht hφ).1

end UniqueCFT.Entropy.Sweep.ArcLoop
end
