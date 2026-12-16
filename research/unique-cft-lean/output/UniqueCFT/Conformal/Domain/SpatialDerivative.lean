module

public import UniqueCFT.Conformal.Domain.Spatial

/-! The Schwartz difference quotient has a common compact support.
Its convergence controls the time derivative of every sharp-time
magnetic test on the full positive heat range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Spatial

open QFTInfra.Foundation QFTModel.Ising3D GNS.Spectrum Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U}
    {A : RealTest →ₗ[ℝ] ℝ → E → E} {f : RealTest} {x : E}
    (P : Spatial hU A)

include P

theorem shift (s r : ℝ) (hx : x ∈ core (groupHeat hU)) :
    A (GNS.shift (r • (-time)) f) s x = A f (s+r) x := by
  apply P.same _ _ _ _ _ x hx
  intro z _
  rw [GNS.shift_apply, smul_neg, sub_neg_eq_add, add_sub_cancel_left]

theorem support {L : ℝ} (hf : Within L f) (s : ℝ) (hs : L < |s|)
    (x : E) (hx : x ∈ core (groupHeat hU)) : A f s x = 0 := by
  have he : A f s x = A 0 s x := by
    apply P.same _ _ _ _ _ x hx
    intro z hz
    have hb : |s| ≤ ‖z‖ := hz ▸ norm_le_pi_norm z 0
    exact hf _ (hs.trans_le hb)
  rwa [map_zero] at he

theorem error (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ)
    (hx : x ∈ core (groupHeat hU)) :
    Tendsto (fun r => A (errorTest f r) s x) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨L,hL,hs⟩ := errorTest_within hf
  obtain ⟨C, _, hb⟩ := P.estimate L hL
  obtain ⟨t,ht,y,rfl⟩ := small_time hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hu := (((errorTest_tendsto f).const_mul C).mul_const (t^(-P.exponent))).mul_const ‖y‖
  rw [mul_zero, zero_mul, zero_mul] at hu
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hs.mono fun r hr => hb _ hr s t ht y) hu

theorem derivative (hf : HasCompactSupport (f : Point 2 → ℝ)) (s : ℝ)
    (x : E) (hx : x ∈ core (groupHeat hU)) :
    HasDerivAt (fun u => A f u x) (A (derivativeTest f) s x) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have h := (P.error hf s hx).norm
  simp only [norm_zero, errorTest, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
    P.shift s _ hx] at h
  exact h

theorem exists_slice (hf : HasCompactSupport (f : Point 2 → ℝ)) : Nonempty (Slice hU (A f)) := by
  obtain ⟨L, hL, hs⟩ := within_of_compact hf
  obtain ⟨C, hC, hb⟩ := P.estimate L hL
  exact ⟨⟨P.exponent, C * size f, L, P.subcritical, mul_nonneg hC (size_nonneg f),
    P.symmetric f hf, hb _ hs, P.support hs, fun x hx => continuous_iff_continuousAt.mpr
      fun s => (P.derivative hf s x hx).continuousAt⟩⟩

end UniqueCFT.Diamond.Domain.Magnetic.Spatial
end
