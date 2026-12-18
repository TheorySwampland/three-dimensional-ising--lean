module

public import StressTensor.Charge.Limit
public import StressTensor.Template
import UniqueCFT.Conformal.DistributionMoment

/-! Evaluate the local dilation on the magnetic side. Removing a scalar
matrix from the velocity gradient uses an identity of the actual lattice
template and the prescribed joint limit, with no extra linearity axiom. -/

@[expose] public section
noncomputable section
namespace StressTensor.Charge

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {Δ t : ℝ} {χ : ℝ → ℝ} {f F : Point 2 → ℝ}
    {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {T : StressInsertion}

theorem discard_scalar (hl : HasSmearedLimit ν z ℓ T)
    {m : ℕ} {g : Fin m → RealTest} (hg : IsCompactFamily g)
    {A H : Point 2 → Tensor} (hA : IsTensorTest A) (hH : IsTensorTest H)
    {ρ : Point 2 → ℝ} (he : ∀ u, A u = H u + ρ u • (1 : Tensor)) :
    T.smeared m A g = T.smeared m H g := by
  have hc (σ : SpinConfiguration) (x : Site) (u : Point 2) :
      contract (latticeTensor ℓ σ x) (A u) = contract (latticeTensor ℓ σ x) (H u) := by
    have h : H u = A u - ρ u • (1 : Tensor) := by rw [he, add_sub_cancel_right]
    rw [h, contract_comm _ (_ - _), contract_sub_left, contract_smul_left, contract_one,
      tensor_trace, mul_zero, sub_zero, contract_comm]
  refine tendsto_nhds_unique ((hl m g hg A hA).congr fun a => ?_) (hl m g hg H hH)
  simp only [smearedMoment, hc]

theorem compact_pair {a b : RealTest} (ha : HasCompactSupport (a : Point 2 → ℝ))
    (hb : HasCompactSupport (b : Point 2 → ℝ)) : IsCompactFamily ![a, b] := by
  intro i
  fin_cases i <;> assumption

/-- Only the first magnetic insertion moves inside the dilation cutoff. -/
theorem ward_pair (hl : HasSmearedLimit ν z ℓ T) (hw : HasWardIdentity μ Δ T)
    {a b : RealTest} (hab : IsCompactFamily ![a, b])
    {v : Fin 3 → RealTest} (hv : IsCompactFamily v) (hs : IsTensorTest (strain v))
    {H : Point 2 → Tensor} (hH : IsTensorTest H)
    {ρ : Point 2 → ℝ} (he : ∀ u, strain v u = H u + ρ u • (1 : Tensor))
    (hb : wardTest Δ v b = 0) :
    T.smeared 2 H ![a, b] = mixedMoment μ ![wardTest Δ v a, b] := by
  rw [← discard_scalar hl hab hs hH he, hw 2 ![a, b] hab v hv, Fin.sum_univ_two]
  have h0 : Function.update ![a, b] 0 (wardTest Δ v (![a, b] 0)) = ![wardTest Δ v a, b] := by
    funext i
    fin_cases i <;> simp
  have h1 : Function.update ![a, b] 1 (wardTest Δ v (![a, b] 1)) = ![a, 0] := by
    funext i
    fin_cases i <;> simp [hb]
  rw [h0, h1]
  simp [mixedMoment, Fin.prod_univ_two]

/-- Unit two-point normalization on a disjoint pair of supports. -/
theorem Window.response_eq (w : Window Δ χ f F) (ht : 0 < t) (hd : Separated χ f F t)
    (hK : RepresentsSeparatedMoments μ K)
    (hu : ∀ x y : Point 2, x ≠ y → K 2 ![x, y] = radius (x - y) ^ (-2 * Δ))
    {a b : RealTest} (ha : ∀ x, a (t ^ 2 • x) = F x)
    (hb : ∀ y, b (e + t ^ 2 • y) = f y) :
    (∫ q, response Δ f F t q) = jac t * mixedMoment μ ![a,b] := by
  obtain ⟨hca, hsa⟩ := dilated_support (sq_pos_of_pos ht) ha w.compactF
  obtain ⟨hcb, hsb⟩ := outer_support (sq_pos_of_pos ht) hb w.compact
  have hinj (y) (hy : y ∈ tsupport (wardProduct ![a,b])) : Function.Injective y := by
    have hs := tsupport_wardProduct ![a,b] hy
    obtain ⟨u, h₁, hu⟩ := hsa (hs 0)
    obtain ⟨v, h₂, hv⟩ := hsb (hs 1)
    have hne : y 0 ≠ y 1 := by
      rw [← hu, ← hv]
      exact hd.pair u (Or.inr h₁) v h₂
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne he).elim
    · exact (hne he.symm).elim
    · rfl
  have he := (integral_wardProduct hK (hasCompactSupport_wardProduct
    (compact_pair hca hcb)) hinj).2
  rw [← he, ← pair_integral (fun y => K 2 y * wardProduct ![a,b] y) t]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [response, probes, wardProduct, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, ha, hb]
  by_cases hx : F q.1 = 0
  · rw [hx, zero_mul, mul_zero, mul_zero]
  by_cases hy : f q.2 = 0
  · rw [hy, mul_zero, mul_zero, mul_zero]
  rw [hu _ _ (hd.pair _ (Or.inr (subset_tsupport _ hx)) _ (subset_tsupport _ hy))]

end StressTensor.Charge
end
