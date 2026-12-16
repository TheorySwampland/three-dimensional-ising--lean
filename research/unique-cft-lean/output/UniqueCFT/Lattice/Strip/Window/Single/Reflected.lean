module

public import UniqueCFT.Lattice.Strip.Window.Single.Pairing
public import UniqueCFT.Lattice.Transfer.TwoSided
public import UniqueCFT.Lattice.Transfer.UnitProxy
public import UniqueCFT.Lattice.Transfer.Markov
public import UniqueCFT.Field.Spectrum.Mirror

/-! Reflection error of a convergent plane prediction. Separation by the
plane germ annihilates the pairing of the prediction residual with every
negative-time test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open UniqueCFT.Transfer (germSpace Samples planeFunction reflectSpin reflectedError)
open Coupling (law localField)
open GNS.Spectrum.Wick (reflectLp reflectLp_pos)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {V : ℕ → Finset PlaneSite} {F G : ℕ → SpinConfiguration → ℝ}
    {v w : Lp ℝ 2 μ.toMeasure} {f : ∀ n, Pattern (V n) → ℝ}

theorem samples_of_observe {x : Plane μ}
    (hf : Tendsto (fun n => observe r n (V n) (f n)) atTop (𝓝 (embed μ x))) :
    Samples r (fun n => planeFunction (f n)) x.val := by
  refine ⟨fun n => ?_, _, hf, fun n => observe_ae r n _ (f n)⟩
  exact (measurable_of_finite (f n)).comp ((show Measurable (readPattern (V n)) from
    Measurable.of_eval fun i => measurable_pi_apply i.val).comp measurable_planeRead)

theorem samples_sub (hF : Samples r F v) (hG : Samples r G w) :
    Samples r (fun n σ => F n σ - G n σ) (v - w) := by
  obtain ⟨mf, x, ht, hx⟩ := hF
  obtain ⟨mg, y, hu, hy⟩ := hG
  refine ⟨fun n => (mf n).sub (mg n), fun n => x n - y n, ?_, fun n => ?_⟩
  · rw [map_sub]
    exact ht.sub hu
  · filter_upwards [Lp.coeFn_sub (x n) (y n), hx n, hy n] with z hz h₁ h₂
    rw [hz, Pi.sub_apply, h₁, h₂]

theorem reflected_error (hF : Samples r F v)
    (hG : Samples r (fun n σ => F n (reflectSpin σ)) (reflectLp r.limit v))
    (hv : v ∈ lpMeas ℝ ℝ (localField positiveTime) 2 μ.toMeasure)
    (hf : Tendsto (fun n => observe r n (V n) (f n)) atTop
      (𝓝 (embed μ ((germSpace μ Set.univ).orthogonalProjectionOnto v)))) :
    Tendsto (fun n => reflectedError ν (F n) (planeFunction (f n))) atTop (𝓝 0) := by
  let P := germSpace μ Set.univ
  let y := reflectLp r.limit v
  have h := samples_of_observe r hf
  have ht := (samples_sub r hF h).pairing (samples_sub r hG h)
  have he : ⟪v - P.starProjection v, y - P.starProjection v⟫ = 0 := by
    have hs : ⟪v, y⟫ = ⟪P.starProjection v, P.starProjection y⟫ :=
      UniqueCFT.Transfer.germ_separation r.limit v hv y (reflectLp_pos r.limit hv)
    have ho := P.starProjection_inner_eq_zero y _ (P.starProjection_apply_mem v)
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at ho
    rw [inner_sub_right, P.starProjection_inner_eq_zero v _ (P.starProjection_apply_mem v),
      sub_zero, inner_sub_left, hs, ho, sub_self]
  change Tendsto _ _ (𝓝 ⟪v - P.starProjection v, y - P.starProjection v⟫) at ht
  rw [he] at ht
  simpa only [reflectedError, Real.sqrt_zero] using ht.sqrt


end Single

end UniqueCFT.StripWindow
end
