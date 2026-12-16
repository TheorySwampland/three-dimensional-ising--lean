module

public import UniqueCFT.Conformal.Domain.SharpVelocity

/-! A bound on the translated time-test derivative implies a vanishing
heat commutator. This step uses only the original translation group and
the positive spectrum theorem, before imposing any spatial localization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open Set Filter GNS.Spectrum
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U} {A : E → E}

/-- The derivative acts on the translated test only. -/
structure MotionBound (hU : PositiveSpectrum U) (A : E → E) where
  exponent : ℝ
  constant : ℝ
  subcritical : exponent < 1
  nonneg : 0 ≤ constant
  velocity : E → E
  derivative : ∀ x ∈ core (groupHeat hU), HasDerivAt (orbit U A x) (velocity x) 0
  bound : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
    ‖velocity ((groupHeat hU).T t x)‖ ≤ constant * t^(-exponent) * ‖x‖

theorem Seed.small (F : Seed hU A) (H : MotionBound hU A) :
    SmallCommutator (groupHeat hU) A := by
  let B := fun x => Complex.I⁻¹ • H.velocity x
  have hgen (s : ℝ) (hs : 0 < s) (x : E) :
      A ((groupHeat hU).T s x) ∈ U.generatorDomain ∧
      energy U (A ((groupHeat hU).T s x)) - A (energy U ((groupHeat hU).T s x)) =
        B ((groupHeat hU).T s x) := by
    apply F.generator hs x
    rw [show Complex.I • B ((groupHeat hU).T s x) = H.velocity ((groupHeat hU).T s x) from
      smul_inv_smul₀ Complex.I_ne_zero _]
    exact H.derivative _ (mem_core _ hs x)
  have hb (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) (x : E) :
      ‖B ((groupHeat hU).T s x)‖ ≤ H.constant * s^(-H.exponent) * ‖x‖ := by
    simpa only [B, norm_smul, norm_inv, Complex.norm_I, inv_one, one_mul] using
      (show ‖H.velocity ((groupHeat hU).T s x)‖ ≤ _ from H.bound s hs x)
  have hp := sub_pos.mpr H.subcritical
  refine ⟨fun t => H.constant / (1-H.exponent) * t ^ (1-H.exponent), ?_, ?_⟩
  · have ht := (Real.continuous_rpow_const hp.le).tendsto 0
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (ht.const_mul (H.constant / (1-H.exponent))).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1) : ∀ᶠ t : ℝ in 𝓝 0, t < 1).filter_mono
      nhdsWithin_le_nhds] with t (ht : 0 < t) ht'
  refine ⟨mul_nonneg (div_nonneg H.nonneg hp.le) (Real.rpow_pos_of_pos ht _).le, ?_⟩
  rintro _ ⟨u, hu, y, rfl⟩
  exact commutator_bound hU A B F.real_linear (fun s hs x => (hgen s hs x).1) hb
    (fun s hs x => (hgen s hs x).2) H.subcritical ⟨ht, ht'.le⟩ hu y

end UniqueCFT.Diamond.Domain.Magnetic
end
