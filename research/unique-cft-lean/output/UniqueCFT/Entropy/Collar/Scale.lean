module

public import UniqueCFT.Entropy.Collar.Short
public import UniqueCFT.Entropy.Roll.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dilation and rotation of the straight sweep, including both signs
on the initial circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Probe

open Set Metric Real UniqueCFT.Entropy.Sweep

variable {R κ h b δ N : ℝ} {z : ℂ}

theorem rotate_probe (R b δ : ℝ) : rotation (pole b δ) '' probe R b δ = reserve R b δ :=
  Set.image_preimage_eq _ (rotation (pole b δ)).surjective

private theorem scaled_inset (hn : 0 < N) (R b β : ℝ) (z : ℂ) :
    Chart.Inset (N*R) b β (N • z) ↔ Chart.Inset R b β z := by
  have he : Chart.height (N*R) (N • z) = N^2*Chart.height R z := by
    rw [Chart.height_norm,Chart.height_norm,norm_smul,Real.norm_of_nonneg hn.le]
    ring
  have hg : Chart.gap (N*R) (N • z) = N^2*Chart.gap R z := by
    simp only [Chart.gap,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  have hp := sq_pos_of_pos hn
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    rw [he,hg] at h₁
    rw [hg,Complex.smul_re,smul_eq_mul] at h₂
    rw [hg] at h₃
    constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [h₁,h₂,h₃]
  rintro ⟨h₁,h₂,h₃⟩
  constructor
  · rw [he,hg]
    linarith only [mul_le_mul_of_nonneg_left h₁ hp.le]
  · rw [hg,Complex.smul_re,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left h₂ hp.le]
  rw [hg]
  linarith only [mul_le_mul_of_nonneg_left h₃ hp.le]

theorem magnify_reserve (hn : 0 < N) (R b δ : ℝ) :
    magnify N (reserve R b δ) = reserve (N*R) b δ := by
  apply Entropy.Sweep.Roll.Guard.magnify_eq hn
  intro z
  simp only [reserve,mem_ofPred_eq,norm_smul,Real.norm_of_nonneg hn.le,scaled_inset hn,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [show 8*(N*R) = N*(8*R) by ring,show N*R/2 = N*(R/2) by ring,
    show -(N*R*sin (tilt δ)/8) = N*(-(R*sin (tilt δ)/8)) by ring]
  simp only [mul_le_mul_iff_right₀ hn]

theorem scaled_swept (hn : 0 < N) :
    N • z ∈ Roll.Linear.swept (N*R) κ (N*h) ↔ z ∈ Roll.Linear.swept R κ h := by
  have he (s : ℝ) : dist (N • z) ((N*s:ℝ):ℂ) < Roll.Linear.live (N*R) κ (N*s) ↔
      dist z (s:ℂ) < Roll.Linear.live R κ s := by
    rw [show ((N*s:ℝ):ℂ) = N • (s:ℂ) by simp [Complex.real_smul],dist_smul₀,
      Real.norm_of_nonneg hn.le,
      show Roll.Linear.live (N*R) κ (N*s) = N * Roll.Linear.live R κ s by unfold Roll.Linear.live; ring,
      mul_lt_mul_iff_right₀ hn]
  constructor
  · rintro ⟨t,ht,ht'⟩
    refine ⟨t/N,⟨div_nonneg ht.1 hn.le,(div_le_iff₀ hn).mpr (ht.2.trans_eq (mul_comm _ _))⟩,?_⟩
    exact (he _).mp (by rwa [mul_div_cancel₀ _ hn.ne'])
  rintro ⟨s,hs,hz⟩
  exact ⟨N*s,⟨mul_nonneg hn.le hs.1,mul_le_mul_of_nonneg_left hs.2 hn.le⟩,(he s).mpr hz⟩

theorem magnify_crown (hn : 0 < N) (R b δ h : ℝ) :
    magnify N (crown R b δ h) = crown (N*R) b δ (N*h) := by
  apply Entropy.Sweep.Roll.Guard.magnify_eq hn
  intro z
  obtain ⟨w,rfl⟩ := (rotation (pole b δ)).surjective z
  rw [← map_smul,crown,crown]
  simp only [mem_image,(rotation (pole b δ)).injective.eq_iff,exists_eq_right,mem_sdiff,scaled_swept hn,mem_closedBall,dist_zero_right,norm_smul,
    Real.norm_of_nonneg hn.le,mul_le_mul_iff_right₀ hn]

end UniqueCFT.Geometry.Collar.Probe
end
