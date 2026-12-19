module

public import StressTensor.IsingIII.Covariance.Remainder

/-! The subtraction in the second argument varies continuously with both
coordinates and vanishes outside the first projection of the support. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance.Joint.Test

open QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff

variable {H : Point 2 × Point 2 → ℝ}

/-- Outside the first-coordinate projection the entire displacement
slice vanishes, including its derivatives at zero. -/
theorem support (hc : HasCompactSupport H) :
    ∃ S : Set (Point 2), IsCompact S ∧
      ∀ y ∉ S, ∀ x, remainder (fun t => H (y, y + t)) x = 0 := by
  refine ⟨Prod.fst '' tsupport H, hc.isCompact.image continuous_fst, fun y hy x => ?_⟩
  have he : (fun t => H (y, y + t)) = fun _ : Point 2 => (0 : ℝ) :=
    funext fun _ => image_eq_zero_of_notMem_tsupport fun hp =>
      hy (Set.mem_image_of_mem Prod.fst hp)
  rw [he]
  simp [remainder, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)]

/-- Displacement derivatives of the slice are vertical derivatives of
the two-point test. -/
theorem vertical (hh : ContDiff ℝ ∞ H) (y z x : Point 2) (n : ℕ) :
    iteratedFDeriv ℝ n (fun t => H (y, y + t)) z (fun _ => x) =
      iteratedFDeriv ℝ n H (y, y + z) (fun _ => (0, x)) := by
  let L := ContinuousLinearMap.inr ℝ (Point 2) (Point 2)
  let g := fun p => H ((y, y) + p)
  have hg : ContDiff ℝ ∞ g := hh.comp (contDiff_const.add contDiff_id)
  have he : (fun t => H (y, y + t)) = g ∘ L := by
    funext t
    simp only [g, L, Function.comp_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero]
  rw [he, L.iteratedFDeriv_comp_right hg _ (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [g, L, iteratedFDeriv_comp_add_left, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    add_zero]

/-- Joint continuity in the center and the displacement. -/
theorem continuous (hh : ContDiff ℝ ∞ H) :
    Continuous (fun p : Point 2 × Point 2 => remainder (fun t => H (p.1, p.1 + t)) p.2) := by
  have hd : Continuous (fun p : Point 2 × Point 2 =>
      iteratedFDeriv ℝ 2 H (p.1, p.1) (fun _ => (0, p.2))) := by
    apply Continuous.eval
    · exact (hh.continuous_iteratedFDeriv (m := 2) (by simp)).comp
        (continuous_fst.prodMk continuous_fst)
    · exact continuous_pi fun _ => continuous_const.prodMk continuous_snd
  simp only [remainder, vertical hh, add_zero]
  have h := hh.continuous
  fun_prop

end StressTensor.IsingIII.Covariance.Joint.Test
