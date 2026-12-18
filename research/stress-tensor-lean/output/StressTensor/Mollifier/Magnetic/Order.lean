module

public import StressTensor.Mollifier.Jet
public import UniqueCFT.Conformal.Domain.TraceKernel
public import UniqueCFT.Field.PlaneRemovalMoment

/-! The Griffiths comparison gives an order-zero bound for a magnetic
reading on each compact support, even when its exterior test is only
square integrable. Use a single diagonal entry as a scalar channel. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Diamond.Domain.Magnetic.Plane (vector vector_ae)
open UniqueCFT.PlaneRemoval (second second_mono)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {f : RealTest}
    {H : Point 2 → Tensor} {K : Set (Point 2)}

open scoped Classical in
def diagonal (H : Point 2 → Tensor) : RealTest :=
  if h : IsTensorTest H then (entry_compact h.1 0 0).toSchwartzMap (h.2.2 0 0) else 0

theorem diagonal_apply (h : IsTensorTest H) (x : Point 2) :
    diagonal H x = H x 0 0 := by
  rw [diagonal,dite_eq_left h]
  rfl

theorem vector_sub_smul (f g : RealTest) (c : ℝ) :
    vector hμ (f - c • g) = vector hμ f - c • vector hμ g := by
  apply Lp.ext
  filter_upwards [vector_ae hμ (f - c • g),vector_ae hμ f,vector_ae hμ g,
    Lp.coeFn_sub (vector hμ f) (c • vector hμ g),Lp.coeFn_smul c (vector hμ g)]
    with ω h₁ h₂ h₃ h₄ h₅
  simp only [h₁,h₄,Pi.sub_apply,h₂,h₅,Pi.smul_apply,h₃,map_sub,map_smul]

theorem vector_smul (f : RealTest) (c : ℝ) :
    vector hμ (c • f) = c • vector hμ f := by
  apply Lp.ext
  filter_upwards [vector_ae hμ (c • f),vector_ae hμ f,Lp.coeFn_smul c (vector hμ f)]
    with ω h₁ h₂ h₃
  simp only [h₁,h₃,Pi.smul_apply,h₂,map_smul]

theorem vector_square (f : RealTest) : ‖vector hμ f‖ ^ 2 = second μ f := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,second]
  refine integral_congr_ae ?_
  filter_upwards [vector_ae hμ f] with ω hω
  rw [Real.inner_apply,hω,sq]

theorem vector_bound (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : RealTest), tsupport ⇑f ⊆ K →
      ∀ b : ℝ, 0 ≤ b → (∀ x, |f x| ≤ b) → ‖vector hμ f‖ ≤ C * b := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall 0
  let R := |r| + 1
  let u : ContDiffBump (0 : Point 2) := ⟨R, R+1, by unfold R; positivity,lt_add_one R⟩
  let U : RealTest := u.hasCompactSupport.toSchwartzMap u.contDiff
  refine ⟨‖vector hμ U‖,norm_nonneg _,fun f hf b hb he => ?_⟩
  have hm (x : Point 2) : |f x| ≤ (b • U) x := by
    change |f x| ≤ b * u x
    by_cases hx : f x = 0
    · rw [hx,abs_zero]
      exact mul_nonneg hb u.nonneg
    have hy := mem_closedBall.mp (hr (hf (subset_tsupport _ hx)))
    have hu : x ∈ closedBall 0 u.rIn := mem_closedBall.mpr
      (hy.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    rw [u.one_of_mem_closedBall hu,mul_one]
    exact he x
  have hn := second_mono hμ hm
  rw [← vector_square hμ,← vector_square hμ,vector_smul,norm_smul,Real.norm_of_nonneg hb,
    mul_comm b] at hn
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hb)).mp hn

def reading (G : Lp ℝ 2 μ.toMeasure) (H : Point 2 → Tensor) : ℝ :=
  ⟪G,vector hμ (diagonal H)⟫

theorem linear (G : Lp ℝ 2 μ.toMeasure) : Linear (reading hμ G) := by
  intro H F hH hF c
  have hd : diagonal (fun x => H x - c • F x) = diagonal H - c • diagonal F := by
    ext x
    rw [diagonal_apply (test_sub hH hF c)]
    change H x 0 0 - c * F x 0 0 = diagonal H x - c * diagonal F x
    rw [diagonal_apply hH,diagonal_apply hF]
  simp only [reading,hd,vector_sub_smul,inner_sub_right,real_inner_smul_right]

theorem order (G : Lp ℝ 2 μ.toMeasure) (hK : IsCompact K) : Order (reading hμ G) K 0 := by
  obtain ⟨C,hC,hb⟩ := vector_bound hμ hK
  refine ⟨‖G‖ * C,by positivity,fun H hH hk b hp hm => ?_⟩
  have ht : tsupport ⇑(diagonal H) ⊆ K := by
    rw [show ⇑(diagonal H) = (fun x => H x 0 0) from funext (diagonal_apply hH)]
    exact (entry_support H 0 0).trans hk
  rw [mul_assoc]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (hb _ ht b hp fun x => ?_) (norm_nonneg _))
  rw [diagonal_apply hH,← Real.norm_eq_abs]
  simpa only [norm_iteratedFDeriv_zero] using hm 0 0 0 le_rfl x

end StressTensor.Mollifier.Magnetic
end
