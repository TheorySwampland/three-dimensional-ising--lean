module

public import UniqueCFT.Entropy.Contact.Scale

/-! Transport of the entire real finite-arm law to another positive
radius. This step uses equality of the readings and needs no additional
finiteness hypotheses on the target radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M N : Set ℂ → VonNeumannAlgebra H} {k r g : ℝ}

theorem PlanarMap.armLaw_scale (h : PlanarMap Ω M N (fun z => k • z)) (hΩ : ‖Ω‖ = 1)
    (hk : 0 < k) (hl : ArmLaw (netContact Ω M (k*r)) g) :
    ArmLaw (netContact Ω N r) (k*g) where
  nonneg u v hu hv := by
    rw [← h.contact_scale hΩ hk]
    exact hl.nonneg _ _ (mul_nonneg hk.le hu) (mul_nonneg hk.le hv)
  mono u hu v hv w hw hvw := by
    rw [← h.contact_scale hΩ hk,← h.contact_scale hΩ hk]
    exact hl.mono _ (mul_nonneg hk.le hu) (mul_nonneg hk.le hv)
      (mul_nonneg hk.le hw) (mul_le_mul_of_nonneg_left hvw hk.le)
  chain u v w hu hv hw := by
    simp only [← h.contact_scale hΩ hk,mul_add]
    exact hl.chain _ _ _ (mul_nonneg hk.le hu) (mul_nonneg hk.le hv) (mul_nonneg hk.le hw)
  bound u v hu hv := by
    rw [← h.contact_scale hΩ hk,← mul_assoc,mul_comm (min u v),mul_min_of_nonneg _ _ hk.le]
    exact hl.bound _ _ (mul_nonneg hk.le hu) (mul_nonneg hk.le hv)

theorem PlanarMap.slope_of_law (h : PlanarMap Ω M N (fun z => k • z)) (hΩ : ‖Ω‖ = 1)
    (hk : 0 < k) (hl : ArmLaw (netContact Ω M (k*r)) g) :
    k * armSlope (netContact Ω M (k*r)) = armSlope (netContact Ω N r) :=
  h.slope_scale hΩ hk hl (h.armLaw_scale hΩ hk hl)

end UniqueCFT.Entropy.Sweep
end
