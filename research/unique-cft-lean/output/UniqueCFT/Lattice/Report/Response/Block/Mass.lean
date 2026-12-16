module

public import UniqueCFT.Lattice.Report.Response.Block.Gain

/-! A single probability in a block formula changes by at most its
Lipschitz constant times the sum of the prediction errors. The same
estimate applies to every admissible perturbation at the fine level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open Response.Block (entries U absError target error_local)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {s n : ℕ}
    {A : Type} [Fintype A] {φ : A → A} {r m : ℝ}

namespace Formula

variable (F : Formula φ r m)

theorem mass_change (b : A) (u v : F.I → ℝ) :
    |(F.law u).mass b - (F.law v).mass b| ≤
      ((F.regular b).1.choose : ℝ) * ∑ j, |u j - v j| := by
  rw [← Real.dist_eq]
  apply ((F.regular b).1.choose_spec.dist_le_mul u v).trans
  refine mul_le_mul_of_nonneg_left ?_ (F.regular b).1.choose.property
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i => |u i - v i|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)

theorem mean_change {X : Type} [Fintype X] (q : Law X) (b : A) (u : X → F.I → ℝ)
    (v : F.I → ℝ) :
    |q.mean (fun x => (F.law (u x)).mass b) - (F.law v).mass b| ≤
      ((F.regular b).1.choose : ℝ) * ∑ j, q.mean (fun x => |u x j - v j|) := by
  have h := q.mean_mono (fun x => F.mass_change b (u x) v)
  rw [Law.mean_const_mul, Law.mean_sum _ _ (fun j x => |u x j - v j|)] at h
  rw [← q.mean_const ((F.law v).mass b), ← Law.mean_sub]
  exact (q.abs_mean_le _).trans h

theorem effective_error (ν : CriticalState) (p : NormalizationTest)
    (K : Site → Instrument A) (H : A → ℝ) (t : ℝ) (b : A)
    (hs : 0 < s) (hn : 0 < n) (hr : r + 1/(2*n:ℝ) < 1/2) :
    (∫ σ, |(F.effective n t H K σ).mass b -
      (F.sensor.read (normalizedMagnetization ν p ((s*n:ℕ):ℝ)⁻¹ σ)).mass b| ∂ν.val.toMeasure) ≤
      ((F.regular b).1.choose : ℝ) * ∑ j, absError ν p s n K H (F.test j) t := by
  let d := fun (j : F.I) (σ : SpinConfiguration) => ((entries K n).kernel σ).mean
    (fun x => |t * U n (F.test j) H x - target ν p (s*n) (F.test j) σ|)
  have hi (j : F.I) (_ : j ∈ Finset.univ) : Integrable (d j) ν.val.toMeasure :=
    (error_local ν p hs hn hr ((F.interior j).2.trans Metric.ball_subset_closedBall)
      K H t (fun z => |z|)).integrable ν.val
  have he : (∑ j, absError ν p s n K H (F.test j) t) =
      ∫ σ, ∑ j, d j σ ∂ν.val.toMeasure := (integral_finsetSum _ hi).symm
  rw [he, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((integrable_finsetSum _ hi).const_mul _) (.of_forall fun σ => ?_)
  exact F.mean_change ((entries K n).kernel σ) b (fun x j => t * U n (F.test j) H x)
    (fun j => target ν p (s*n) (F.test j) σ)

end Formula

theorem Allowed.mass_error (W : Allowed P s) (i : P.menu.I) (t : ℝ) (b : P.menu.A)
    (hn : 0 < n) (hr : P.menu.radius i + 1/(2*n:ℝ) < 1/2) :
    (∫ σ, |(W.output n i t σ).mass b -
      ((P.menu.rule i).sensor.read (normalizedMagnetization ν p ((s*n:ℕ):ℝ)⁻¹ σ)).mass b|
        ∂ν.val.toMeasure) ≤
      (((P.menu.rule i).regular b).1.choose : ℝ) *
        ∑ j, absError ν p s n W.copies P.menu.mark ((P.menu.rule i).test j) t :=
  (P.menu.rule i).effective_error ν p W.copies P.menu.mark t b W.pos hn hr

end UniqueCFT.Report
end
