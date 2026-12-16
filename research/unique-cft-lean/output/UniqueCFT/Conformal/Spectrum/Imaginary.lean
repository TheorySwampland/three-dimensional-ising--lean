module

public import UniqueCFT.Conformal.Spectrum.Regular

/-! A bounded heat regularization of a symmetric field is asymptotically
real in every diagonal matrix coefficient. The vector need not belong
to the field domain. This is used on the energy of a test vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Edge.Regular

open QFTInfra.WightmanAxiom QFTModel.Ising3D Diamond.Domain Filter
open scoped InnerProductSpace Topology

variable {R : WightmanFamily 2} {f : RealTest} (F : Regular R f)

private theorem imaginary_bound {t c : ℝ} (ht : 0 < t)
    (h : ∀ z ∈ hot R, ‖F.A ((timeHeat R).T t z) - (timeHeat R).T t (F.A z)‖ ≤ c * ‖z‖)
    (z : space R) :
    |(⟪z,F.A ((timeHeat R).T t z)⟫_ℂ).im| ≤ ‖z‖ * (c * ‖z‖) := by
  have hd (x : space R) (hx : x ∈ hot R) :
      |(⟪x,F.A ((timeHeat R).T t x)⟫_ℂ).im| ≤ ‖x‖ * (c * ‖x‖) := by
    let v := F.A ((timeHeat R).T t x)
    have hk : ⟪x,(timeHeat R).T t (F.A x)⟫_ℂ = ⟪v,x⟫_ℂ := by
      have hs : ⟪(timeHeat R).T t x,F.A x⟫_ℂ = ⟪x,(timeHeat R).T t (F.A x)⟫_ℂ :=
        heat_inner (positiveSpectrum R Diamond.time time_future) ht.le x (F.A x)
      exact hs.symm.trans (F.seed.symmetric _ (Magnetic.mem_core _ ht x) _ hx).symm
    have hb := (Complex.abs_im_le_norm ⟪x,v - (timeHeat R).T t (F.A x)⟫_ℂ).trans
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h _ hx) (norm_nonneg x)))
    rw [inner_sub_right,hk,Complex.sub_im] at hb
    have hi : (⟪v,x⟫_ℂ).im = -(⟪x,v⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
    change |(⟪x,v⟫_ℂ).im| ≤ _
    rw [abs_le] at hb ⊢
    constructor <;> linarith
  have hc : Continuous (fun x : space R => |(⟪x,F.A ((timeHeat R).T t x)⟫_ℂ).im|) :=
    (Complex.continuous_im.comp (continuous_id.inner (F.seed.continuous ht).continuous)).abs
  refine (isClosed_le hc (continuous_norm.mul (continuous_const.mul continuous_norm))).mem_of_tendsto
    (timeHeat_tendsto R z) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact hd _ (Magnetic.mem_core _ hs z)

theorem imaginary_zero (x : space R) :
    Tendsto (fun t => (⟪x,F.A ((timeHeat R).T t x)⟫_ℂ).im) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := F.small
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hb := (hc.mul_const ‖x‖).const_mul ‖x‖
  rw [zero_mul,mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hb
  filter_upwards [h,self_mem_nhdsWithin] with t ht (ht' : 0 < t)
  exact F.imaginary_bound ht' ht.2 x

end UniqueCFT.GNS.Spectrum.Edge.Regular
end
