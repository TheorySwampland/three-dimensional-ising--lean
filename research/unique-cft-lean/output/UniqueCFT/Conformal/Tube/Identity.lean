module

public import UniqueCFT.Conformal.Tube.RealBoundary

/-! The real-time distributional Ward identity determines a holomorphic
identity throughout the absolute forward tube. The continuation is any
Wick kernel with the specified Wightman boundary value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Tube

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {n : ℕ} {F : ComplexConfig 2 n → ℂ} {R : WightmanFamily 2} {Δ : ℝ}

/-- The joint test can be taken directly from the original real tensor. -/
theorem real_ward_transpose (h : Diamond.RealTimeWard Δ R.W)
    {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    {u : Test 2 n} (hu : ∀ x, u x = ∏ i, (f i (x i) : ℂ)) :
    ∑ i, R.W n (transpose Δ i u) = 0 := by
  choose g hg using fun i => exists_variation Δ (f i) (hf i)
  exact h n f hf g hg (fun i => transpose Δ i u) fun i => transpose_product Δ hu i (hg i)

/-- The polynomial differential operator satisfies the Ward equation at
every complex point of the whole forward tube. -/
theorem residual_zero (h : Diamond.RealTimeWard Δ R.W)
    (hF : DifferentiableOn ℂ F (forwardTube 2 n)) (hb : HasBoundaryValue F (R.W n)) :
    ∀ z ∈ forwardTube 2 n, residual Δ F z = 0 := by
  let w : Test 2 n →ₗ[ℂ] ℂ := IsLinearMap.mk' _ (R.axioms.linear n)
  have hB : Boundary F w := ⟨hF, fun f _ => hb f⟩
  have hD := hB.residual Δ
  apply zero_of_real_tensors hD.holo
  intro f hf η hη
  let g (i : Fin n) : SchwartzMap (Point 2) ℂ := SchwartzMap.postcompCLM Complex.ofRealCLM (f i)
  have hg (i) : HasCompactSupport (g i : Point 2 → ℂ) :=
    (hf i).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨u, hu, hc⟩ := IsingI.exists_compact_tensor g hg
  have hx : ∀ x, u x = ∏ i, (f i (x i) : ℂ) := hu
  have heq : ∑ i, w (transpose Δ i u) = 0 := real_ward_transpose h hf hx
  have ht := hD.limit u hc η hη
  rw [heq] at ht
  simpa only [hx] using ht

end UniqueCFT.Tube
end
