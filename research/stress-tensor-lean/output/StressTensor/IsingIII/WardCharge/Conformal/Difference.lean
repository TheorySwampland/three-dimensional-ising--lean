module

public import StressTensor.IsingIII.WardCharge.Conformal.Transport
public import StressTensor.IsingIII.WardCharge.Conformal.Potential

/-! Differentiate the exact normalized magnetic readings at fixed
separation. Their derivatives are expressed entirely in terms of
charges and zeroth-order values before taking the difference limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

open MagneticPair

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {q e f : Point 2}
    {χ : RealTest} {g : Generator} {K : MixedKernel} {Δ c : ℝ}

def pairDifference (Δ : ℝ) (K : MixedKernel) (A : Fin k → Tensor)
    (q e f : Point 2) (r : ℝ) (z : Position k m) : ℝ :=
  (normalizedPair Δ K z.1 z.2 A q e r - normalizedPair Δ K z.1 z.2 A q f r) / r ^ 3

def responseDifference (Δ : ℝ) (K : MixedKernel) (A : Fin k → Tensor)
    (g : Generator) (χ : RealTest) (q e f : Point 2) (r : ℝ) (z : Position k m) : ℝ :=
  (chargePair Δ K z.1 z.2 A g χ q e r - chargePair Δ K z.1 z.2 A g χ q f r) / r ^ 3 -
    (potentialPair Δ K z.1 z.2 A g χ q e r - potentialPair Δ K z.1 z.2 A g χ q f r) / r ^ 3

private theorem single_drive (hK : IsSmoothOffDiagonal K) (hW : LocalWard Δ K k)
    (hs : IsSeparated (Fin.cons q x) y) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 0)
    (hx : ConstantNear χ x) (hy : ConstantNear χ y)
    (A : Fin k → Tensor) (g : Generator) (he : radius e = 1) :
    ∀ᶠ w : ℝ × Position k m in (𝓝[>] 0) ×ˢ 𝓝 (x,y),
      let F := fun z : Position k m => normalizedPair Δ K z.1 z.2 A q e w.1
      DifferentiableAt ℝ F w.2 ∧
        fderiv ℝ F w.2 (drift g χ w.2) =
          chargePair Δ K w.2.1 w.2.2 A g χ q e w.1 -
          potentialPair Δ K w.2.1 w.2.2 A g χ q e w.1 := by
  filter_upwards [nearby_ends hs (hx.cons hq) hy he,
    tendsto_fst.eventually (near_ends hq e)] with w hw ht
  have hd := pair_drift hK hw.1 ht.1.eq_of_nhds ht.2.eq_of_nhds A g Δ
  refine ⟨hd.1, hd.2.trans ?_⟩
  rw [chargePair, potentialPair, hW _ _ hw.1 A g χ hc hw.2.1 hw.2.2,
    localAction, mul_add, add_sub_cancel_right]

private theorem drive_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → ℝ} {p v : E} {a b c d : ℝ}
    (hF : DifferentiableAt ℝ F p ∧ fderiv ℝ F p v = a - b)
    (hG : DifferentiableAt ℝ G p ∧ fderiv ℝ G p v = c - d) (s : ℝ) :
    DifferentiableAt ℝ (fun z => (F z - G z) / s) p ∧
    fderiv ℝ (fun z => (F z - G z) / s) p v = (a - c) / s - (b - d) / s := by
  have h := (hF.1.hasFDerivAt.fun_sub hG.1.hasFDerivAt).const_mul (s⁻¹)
  simp only [← inv_mul_eq_div]
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv, smul_apply, smul_eq_mul, sub_apply, hF.2, hG.2, sub_sub_sub_comm, mul_sub]

/-- Joint validity in a full product neighborhood of the small positive
separation and the moving spectator configuration. -/
theorem difference_drift (hK : IsSmoothOffDiagonal K) (hW : LocalWard Δ K k)
    (hs : IsSeparated (Fin.cons q x) y) (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 0)
    (hx : ConstantNear χ x) (hy : ConstantNear χ y)
    (A : Fin k → Tensor) (g : Generator) (he : radius e = 1) (hf : radius f = 1) :
    ∀ᶠ w : ℝ × Position k m in (𝓝[>] 0) ×ˢ 𝓝 (x,y),
      DifferentiableAt ℝ (pairDifference Δ K A q e f w.1) w.2 ∧
        fderiv ℝ (pairDifference Δ K A q e f w.1) w.2 (drift g χ w.2) =
          responseDifference Δ K A g χ q e f w.1 w.2 := by
  filter_upwards [single_drive hK hW hs hc hq hx hy A g he,
    single_drive hK hW hs hc hq hx hy A g hf] with w h₁ h₂
  exact drive_difference h₁ h₂ (w.1 ^ 3)

end StressTensor.IsingIII.WardCharge.Conformal
end
