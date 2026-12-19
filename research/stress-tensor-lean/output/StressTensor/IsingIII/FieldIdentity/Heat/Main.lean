module

public import UniqueCFT.Conformal.Spectrum.Heat
public import UniqueCFT.Conformal.Modular.Inclusion.AxisUnique
import UniqueCFT.Conformal.Domain.Conjugate

/-! # Identifying imaginary time from one boundary limit

Translation covariance determines every horizontal slice from its
value on the imaginary axis. Strong continuity then supplies the real
boundary orbit required by half-plane uniqueness.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open UniqueCFT.Diamond.Domain UniqueCFT.GNS.Spectrum Filter
open scoped Topology

/-- A holomorphic orbit with the prescribed real translations and one
vertical norm limit agrees with the positive-spectrum heat orbit.
The original function is only tested in the open upper half-plane. -/
theorem heat_of_boundary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {U : OneParameterUnitaryGroup E} (hU : PositiveSpectrum U)
    {v : ℂ → E} {x : E} (hd : DifferentiableOn ℂ v EOW.UpperHalfPlane)
    (he : ∀ t s : ℝ, 0 < s → v ((t : ℂ) + vertical s) = U.U t (v (vertical s)))
    (hb : Tendsto (fun s : ℝ => v (vertical s)) (𝓝[>] 0) (𝓝 x))
    {s : ℝ} (hs : 0 < s) : v (vertical s) = (groupHeat hU).T s x := by
  let a : ℝ → E := fun r => if 0 < r then v (vertical r) else x
  have ha : ContinuousAt a 0 := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, hw⟩ := Metric.tendsto_nhdsWithin_nhds.mp hb ε hε
    refine ⟨δ, hδ, ?_⟩
    intro r hr
    by_cases h : 0 < r
    · simpa [a, h] using hw (show r ∈ Set.Ioi 0 from h) hr
    simp [a, h, hε]
  let F : ℂ → E := fun z => U.U z.re (a z.im)
  have hf (z : ℂ) (hz : 0 < z.im) : F z = v z := by
    change U.U z.re (if 0 < z.im then v (vertical z.im) else x) = _
    rw [ite_eq_left hz, ← he z.re z.im hz, vertical, Complex.re_add_im]
  have hfc (t : ℝ) : ContinuousAt F (t : ℂ) := by
    have hai : ContinuousAt a (t : ℂ).im := by simpa only [Complex.ofReal_im] using ha
    exact (orbit_joint U).continuousAt.comp
      (Complex.continuous_re.continuousAt.prodMk (hai.comp Complex.continuous_im.continuousAt))
  have him : 0 < (vertical s).im := by simpa only [vertical_im] using hs
  rw [← hf _ him]
  change F (vertical s) = continuation hU (vertical s) x
  refine UniqueCFT.Modular.Inclusion.unique_on_ray (b := 0)
    (hd.congr hf) (continuation_holomorphic hU x)
    (fun t _ => (hfc t).continuousWithinAt)
    (fun t _ => continuation_continuous hU x t (by simp)) ?_ him
  intro t _
  simp [F, a, continuation_real]

end StressTensor.IsingIII.FieldIdentity
