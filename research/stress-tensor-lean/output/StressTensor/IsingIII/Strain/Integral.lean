module

public import StressTensor.IsingIII.Strain.Kernel
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A pointwise lower bound for the two-point rate integrates against
the positive magnetic density on any two disjoint compact windows. -/

@[expose] public section
namespace StressTensor.IsingIII.Strain

open MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT (wardProduct tsupport_wardProduct contDiff_wardProduct
  integral_wardProduct hasCompactSupport_wardProduct)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ c d : ℝ} {f g : RealTest} {v : Fin 3 → RealTest}

private theorem unit_kernel (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K ∧ Lower.PairPower K Δ 1 := by
  obtain ⟨K,hK,_,hu⟩ := h.2.2.1.2
  exact ⟨K,hK,fun x y hxy => by rw [hu x y hxy, mul_one]⟩

private theorem injective_on_product (hsep : Disjoint (tsupport ⇑f) (tsupport ⇑g))
    (y : Config 2 2) (hy : y ∈ tsupport (wardProduct ![f,g])) : Function.Injective y := by
  have hm := tsupport_wardProduct _ hy
  have hn : y 0 ≠ y 1 := Set.disjoint_iff_forall_ne.mp hsep (hm 0) (hm 1)
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hn he).elim
  · exact (hn he.symm).elim
  · rfl

private theorem product_nonneg (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (y : Config 2 2) : 0 ≤ wardProduct ![f,g] y := by
  rw [wardProduct, Fin.prod_univ_two]
  exact mul_nonneg (hf _) (hg _)

/-- A nonzero product of nonnegative separated windows has strictly
positive magnetic moment, without an ordering of the two supports. -/
theorem moment_pos (h : IsMagneticCFTLimit ν z μ R Δ)
    (hcompact : IsCompactFamily ![f,g]) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hsep : Disjoint (tsupport ⇑f) (tsupport ⇑g))
    (hfn : ∃ x, f x ≠ 0) (hgn : ∃ y, g y ≠ 0) :
    0 < mixedMoment μ ![f,g] := by
  obtain ⟨K,hK,hk⟩ := unit_kernel h
  have hinj := injective_on_product hsep
  obtain ⟨hi,hm⟩ := integral_wardProduct hK (hasCompactSupport_wardProduct hcompact) hinj
  rw [← hm]
  let G := fun y : Config 2 2 => K 2 y * wardProduct ![f,g] y
  have hnn : 0 ≤ G := by
    intro y
    by_cases hy : y ∈ tsupport (wardProduct ![f,g])
    · exact mul_nonneg (kernel_pos hk one_pos (hinj y hy)).le (product_nonneg hf hg y)
    simp [G, image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨x,hx⟩ := hfn
  obtain ⟨y,hy⟩ := hgn
  have hw : wardProduct ![f,g] ![x,y] ≠ 0 := by
    rw [wardProduct, Fin.prod_univ_two]
    exact mul_ne_zero hx hy
  have hs := hinj ![x,y] (subset_tsupport _ hw)
  have hc : ContinuousAt G ![x,y] := (WardCharge.magnetic_smooth hK hs).continuousAt.mul
    (contDiff_wardProduct _).continuous.continuousAt
  have hp : G ![x,y] ≠ 0 := mul_ne_zero (kernel_pos hk one_pos hs).ne' hw
  exact (integral_pos_iff_support_of_nonneg hnn hi).mpr
    (volume.measure_pos_of_mem_nhds (hc.eventually_ne hp))

private theorem variation_two (μ : FieldLaw) (f g : RealTest) (Δ : ℝ) (v : Fin 3 → RealTest) :
    (∑ i : Fin 2, mixedMoment μ (Function.update ![f,g] i (wardTest Δ v (![f,g] i)))) =
      mixedMoment μ ![wardTest Δ v f,g] + mixedMoment μ ![f,wardTest Δ v g] := by
  have h₀ : Function.update ![f,g] 0 (wardTest Δ v f) = ![wardTest Δ v f,g] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : Function.update ![f,g] 1 (wardTest Δ v g) = ![f,wardTest Δ v g] := by
    funext i
    fin_cases i <;> rfl
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h₀, h₁]

/-- The sign of either coefficient is unrestricted. The comparison
uses only nonnegativity of the density against which the rate is tested. -/
theorem response_lower (h : IsMagneticCFTLimit ν z μ R Δ)
    (hcompact : IsCompactFamily ![f,g]) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hsep : Disjoint (tsupport ⇑f) (tsupport ⇑g))
    (hr : ∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑g, c ≤ d * rate Δ v x y) :
    c * mixedMoment μ ![f,g] ≤
      d * (mixedMoment μ ![wardTest Δ v f,g] + mixedMoment μ ![f,wardTest Δ v g]) := by
  obtain ⟨K,hK,hk⟩ := unit_kernel h
  have hinj := injective_on_product hsep
  obtain ⟨hi,hm⟩ := integral_wardProduct hK (hasCompactSupport_wardProduct hcompact) hinj
  obtain ⟨hj,ha⟩ := WardCharge.integral_action hK hcompact hinj Δ v
  rw [variation_two] at ha
  rw [← hm, ← ha, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono (hi.const_mul c) (hj.const_mul d)
  intro y
  by_cases hy : y ∈ tsupport (wardProduct ![f,g])
  · have hw := tsupport_wardProduct _ hy
    have hp := kernel_pos hk one_pos (hinj y hy)
    change c * (K 2 y * wardProduct ![f,g] y) ≤
      d * (WardCharge.action Δ v (K 2) y * wardProduct ![f,g] y)
    rw [action_eq_rate hk (hinj y hy) v, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hr _ (hw 0) _ (hw 1)) hp.le) (product_nonneg hf hg y)
  simp [image_eq_zero_of_notMem_tsupport hy]

end StressTensor.IsingIII.Strain
end
