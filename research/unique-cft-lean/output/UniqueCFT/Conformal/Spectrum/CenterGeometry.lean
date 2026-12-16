module

public import UniqueCFT.Conformal.Diamond.FutureRegion
public import UniqueCFT.Conformal.Diamond.NullFrame
public import UniqueCFT.Geometry.Pulse.Develop

/-! In the physical null frame a diamond with tips −r and r is the
causal development of the centered open disk of radius r. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Completion

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski Set Metric
open UniqueCFT.Geometry

theorem shadow_bound (x : ℂ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    closedBall x t ⊆ ball 0 r ↔ ‖x‖ + t < r := by
  constructor
  · intro h
    obtain ⟨u,hu,hx⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖x‖ • u = x := by
      by_cases he : x = 0
      · exact ⟨1,norm_one,by simp [he]⟩
      have hn := norm_ne_zero_iff.mpr he
      exact ⟨‖x‖⁻¹ • x,by rw [norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hn],smul_inv_smul₀ hn x⟩
    have hm : (‖x‖+t) • u ∈ closedBall x t := by
      rw [mem_closedBall,dist_eq_norm,add_smul,hx,add_sub_cancel_left,norm_smul,hu,mul_one,
        Real.norm_of_nonneg ht]
    have hb := h hm
    rwa [mem_ball,dist_zero_right,norm_smul,hu,mul_one,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) ht)] at hb
  · intro h y hy
    rw [mem_ball,dist_zero_right]
    have hd := mem_closedBall.mp hy
    have hb := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at hb
    linarith

theorem physical_cone (x : Point 2) :
    x ∈ openFutureCone 2 ↔ ‖(⟨x 2,x 1⟩ : ℂ)‖ < x 0 := by
  have he : ‖(⟨x 2,x 1⟩ : ℂ)‖^2 = x 1 ^ 2 + x 2 ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    dsimp only
    ring
  simp only [openFutureCone,Set.mem_ofPred_eq,square_eq,Fin.sum_univ_two,
    Fin.succ_zero_eq_one,show (1 : Fin 2).succ = 2 from rfl]
  constructor
  · rintro ⟨ht,hs⟩
    exact (sq_lt_sq₀ (norm_nonneg _) ht.le).mp (by linarith)
  · intro h
    have hp := (norm_nonneg _).trans_lt h
    exact ⟨hp,by linarith [(sq_lt_sq₀ (norm_nonneg _) hp.le).mpr h]⟩

theorem center_iff (r : ℝ) (x : Point 2) :
    x ∈ Diamond.Future.region (-r) (2*r) ↔
      Diamond.nullFrame x ∈ Pulse.develop (ball (0 : ℂ) r) := by
  have hp : Pulse.position (Diamond.nullFrame x) = ⟨x 2,x 1⟩ := by
    apply Complex.ext <;> simp [Pulse.position,Diamond.nullFrame,Wedge.ofSpaceTime]
  have ht : Pulse.time (Diamond.nullFrame x) = x 0 := by
    simp [Pulse.time,Diamond.nullFrame,Wedge.ofSpaceTime]
  change (_ ∈ openFutureCone 2 ∧ _ ∈ openFutureCone 2) ↔
    closedBall (Pulse.position (Diamond.nullFrame x)) |Pulse.time (Diamond.nullFrame x)| ⊆ _
  rw [physical_cone,physical_cone,hp,ht,shadow_bound _ (abs_nonneg _)]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show Diamond.time 0 = 1 from rfl,
    show Diamond.time 1 = 0 from rfl,show Diamond.time 2 = 0 from rfl,mul_zero,mul_one,
    zero_sub,sub_zero]
  rw [show (⟨-x 2,-x 1⟩ : ℂ) = -(⟨x 2,x 1⟩ : ℂ) from rfl,norm_neg]
  rw [← lt_sub_iff_add_lt',abs_lt]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem center (r : ℝ) :
    Diamond.nullFrame '' Diamond.Future.region (-r) (2*r) =
      Pulse.develop (ball (0 : ℂ) r) := by
  ext y
  obtain ⟨x,rfl⟩ := Diamond.nullFrame.surjective y
  change x ∈ Diamond.nullFrame ⁻¹' (Diamond.nullFrame '' _) ↔ _
  rw [preimage_image_eq _ Diamond.nullFrame.injective,center_iff]

end UniqueCFT.GNS.Spectrum.Completion
end
