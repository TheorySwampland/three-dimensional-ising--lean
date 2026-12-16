module

public import UniqueCFT.Conformal.Domain.FutureWhole
public import UniqueCFT.Conformal.Magnetic.HeatLeading
public import UniqueCFT.Conformal.Magnetic.HeatPreserves
public import UniqueCFT.Conformal.Magnetic.PlaneEstimate
public import UniqueCFT.Conformal.Magnetic.WordScale
import Mathlib.Tactic.Positivity

/-!
# From completed diamond heights to scaling of the original field

The same real coefficient works at every observation time. The time
averaging window and the localizing disk can shrink at different
speeds. Their strong limits coincide after each fixed positive heat.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter MeasureTheory Entropy.Planar GNS.Spectrum GNS.Spectrum.Wick
open UniqueCFT.Modular UniqueCFT.Modular.Bisognano
open Diamond.Domain Diamond.Future Diamond.Domain.Magnetic.Plane
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)
    (hp : Completion.PlaneLocal (ground hμ hR).net (represent (orientedPlane hμ hR) ∘ D.openNet))
    (hd : Cyclic (whole hμ hR).commutant (GNS.vacuum R))

theorem whole_time (s t : ℝ) (x : GNS.space R) :
    (wholeGroup hμ hR hd).U s ((GNS.timeGroup R Diamond.time).U t x) =
      (GNS.timeGroup R Diamond.time).U (Real.exp s * t) ((wholeGroup hμ hR hd).U s x) := by
  rw [GNS.timeGroup_apply, GNS.timeGroup_apply, mul_smul]
  exact whole_translation hμ hR hd s _ x

theorem scale_of_whole_approximation {b : ℝ → ℝ}
    (hu : ∀ r : ℝ, 0 < r → Approximation (wholeGroup hμ hR hd) (𝓝[>] 0) b
      (heatPoint P hμ hK hR r) (r • (-energy (GNS.timeGroup R Diamond.time)
        (heatPoint P hμ hK hR r)))) :
    ∃ Δ : ℝ, Tendsto b (𝓝[>] 0) (𝓝 Δ) ∧ IsScaleCovariant μ Δ := by
  obtain ⟨Δ, hΔ, ho⟩ := exists_common_dimension (fun _ => heatPoint_derivative P hμ hK hR)
    hu (heatPoint_ne_zero P hμ hK hR zero_lt_one) zero_lt_one
  exact ⟨Δ, hΔ, scale_of_words hμ hK hR
    (heat_scale_preserves P hμ hK hR (future_le_whole hμ hR) hd
      (wholeMotion_translation hμ hR hd) (wholeMotion_vacuum hμ hR hd)
      (wholeMotion_conjugate hμ hR hd) ho)⟩

include hp hd in
theorem whole_approximation (hH : WindowHeights hμ hR) :
    ∃ b : ℝ → ℝ, ∀ r : ℝ, 0 < r →
      Approximation (wholeGroup hμ hR hd) (𝓝[>] 0) b (heatPoint P hμ hK hR r)
        (r • (-energy (GNS.timeGroup R Diamond.time) (heatPoint P hμ hK hR r))) := by
  obtain ⟨f,hf,hc,hs,hev,hi⟩ := exists_time_window
  obtain ⟨hb,hy,hv⟩ := window_estimate P hμ hK hR D hp hf hc hs hev hd hH
  obtain ⟨b,hb'⟩ := heat_leading P hμ hK hR D (by norm_num : 0 < (80 : ℝ)) hb hy
  let v := timeVector P hμ hK hR f
  let V := wholeGroup hμ hR hd
  let U := GNS.timeGroup R Diamond.time
  let T := (timeHeat R).T
  have ht : Tendsto (fun h : ℝ => 80*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul 80
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      exact mul_pos (by norm_num) hh
  refine ⟨b, fun r hr => ⟨fun h => T r (v h), fun h =>
    T r (velocity V (v h)) + r • (-energy U (T r (v h))),
    fun h => T r (standardVector P hμ hK hR (80*h)),
    timeVector_limit hf.continuous hc hi P hμ hK hR hr,
    (standardVector_limit P hμ hK hR hr).comp ht, ?_, ?_⟩⟩
  · filter_upwards [hv] with h hh
    exact dilation_heat_derivative (positiveSpectrum R Diamond.time time_future)
      (whole_time hμ hR hd) hr hh
  · have hl := (hb' r hr).add
      ((timeVector_energy_limit hf.continuous hc hi P hμ hK hR hr).neg.const_smul r)
    rw [zero_add] at hl
    exact hl.congr fun _ => sub_add_eq_add_sub _ _ _

include hp hK in
theorem scale_of_window_heights (hH : WindowHeights hμ hR) :
    ∃ Δ : ℝ, IsScaleCovariant μ Δ := by
  obtain ⟨h, ⟨L,hL,hl,_,hH'⟩, (hh : 0 < h)⟩ :=
    (hH.and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0))).exists
  have hd' := hH'.separating (by positivity) hl
  obtain ⟨_,hb⟩ := whole_approximation Profile.standard hμ hK hR D hp hd' hH
  obtain ⟨Δ,_,hΔ⟩ := scale_of_whole_approximation Profile.standard hμ hK hR hd' hb
  exact ⟨Δ,hΔ⟩

end UniqueCFT.Magnetic
end
