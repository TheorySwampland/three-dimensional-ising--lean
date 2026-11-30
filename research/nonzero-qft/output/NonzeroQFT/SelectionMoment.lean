module

public import NonzeroQFT.SelectionSupport
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite lattice second moments for compactly supported tests. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory
open scoped BigOperators

private theorem rawMagnetization_apply_eq_sum {a : ℝ}
    (hmesh : IsMagnetizationAtMesh a) (σ : SpinConfiguration) {f : RealTest}
    (A : Finset Site) (hf : ∀ x ∉ A, f (latticePoint a x) = 0) :
    rawMagnetization a σ f = a ^ 3 * ∑ x ∈ A, f (latticePoint a x) * spinValue σ x := by
  have hsum : HasSum (fun x => spinAtom a σ x f) (rawMagnetization a σ f) := by
    simpa only [HasSum, Function.comp_def, sum_apply] using
      ((continuous_eval_const f).tendsto (rawMagnetization a σ)).comp (hmesh.1 σ)
  have hatom (x : Site) :
      spinAtom a σ x f = a ^ 3 * (f (latticePoint a x) * spinValue σ x) := by
    simp [spinAtom]
    ring
  have hzero : ∀ x ∉ A, spinAtom a σ x f = 0 := fun x hx => by
    rw [hatom, hf x hx, zero_mul, mul_zero]
  rw [← hsum.tsum_eq, tsum_eq_sum hzero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => hatom x

/-- Integrating two finite spin sums with translated sites evaluates their weights against
the stationary spin two-point function at the translated displacements. -/
theorem integral_finset_spin_mul (ν : ProbabilityMeasure SpinConfiguration)
    (A B : Finset Site) (w u : Site → ℝ) (v t : Site) (G : Site → ℝ)
    (hs : ∀ x y : Site, (∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure) = G (y - x)) :
    (∫ σ, (∑ x ∈ A, w x * spinValue σ (x + v)) *
      (∑ y ∈ B, u y * spinValue σ (y + t)) ∂ν.toMeasure) =
    ∑ x ∈ A, ∑ y ∈ B, w x * u y * G ((y + t) - (x + v)) := by
  let term (x y : Site) (σ : SpinConfiguration) :=
    (w x * u y) * (spinValue σ (x + v) * spinValue σ (y + t))
  have hmeas (x : Site) : Measurable fun σ : SpinConfiguration => spinValue σ x :=
    (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
      (measurable_pi_apply x)
  have hint (x y : Site) : Integrable (term x y) ν.toMeasure := by
    refine (integrable_const ‖w x * u y‖).mono' ?_ ?_
    · exact (measurable_const.mul ((hmeas _).mul (hmeas _))).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun σ => by
        cases hx : σ (x + v) <;> cases hy : σ (y + t) <;> simp [term, spinValue, hx, hy]
  calc
    _ = ∫ σ, ∑ x ∈ A, ∑ y ∈ B, term x y σ ∂ν.toMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun σ => by
        dsimp only
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
    _ = _ := by
      rw [integral_finsetSum A (fun x _ => integrable_finsetSum B (fun y _ => hint x y))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_finsetSum B (fun y _ => hint x y)]
      exact Finset.sum_congr rfl fun y _ => by
        dsimp only [term]
        rw [integral_const_mul, hs]

/-- The second moment of finitely supported smearings is the sum of their
weights against the stationary spin two-point function. -/
theorem integral_rawMagnetization_mul_eq_sum {ν : ProbabilityMeasure SpinConfiguration}
    {a : ℝ} (hmesh : IsMagnetizationAtMesh a) (G : Site → ℝ)
    (hG : ∀ x y : Site, (∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure) = G (y - x))
    {f g : RealTest} (A B : Finset Site) (hf : ∀ x ∉ A, f (latticePoint a x) = 0)
    (hg : ∀ y ∉ B, g (latticePoint a y) = 0) :
    (∫ σ, rawMagnetization a σ f * rawMagnetization a σ g ∂ν.toMeasure) =
      a ^ 6 * ∑ x ∈ A, ∑ y ∈ B, f (latticePoint a x) * g (latticePoint a y) * G (y - x) := by
  calc
    _ = ∫ σ, a ^ 6 * ((∑ x ∈ A, f (latticePoint a x) * spinValue σ x) *
        (∑ y ∈ B, g (latticePoint a y) * spinValue σ y)) ∂ν.toMeasure := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun σ => by
        dsimp only
        rw [rawMagnetization_apply_eq_sum hmesh σ A hf, rawMagnetization_apply_eq_sum hmesh σ B hg,
          mul_mul_mul_comm, ← pow_add]
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      simpa only [add_zero] using integral_finset_spin_mul ν A B
        (fun x => f (latticePoint a x)) (fun y => g (latticePoint a y)) 0 0 G hG

/-- For nonnegative tests and spin correlations, any finite sum of displaced
site pairs gives a lower bound for the full magnetization second moment. -/
theorem rawMagnetization_product_sum_le {ν : ProbabilityMeasure SpinConfiguration}
    {a : ℝ} (ha : 0 < a) (hmesh : IsMagnetizationAtMesh a) (G : Site → ℝ)
    (hG : ∀ x y : Site, (∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure) = G (y - x))
    (hG0 : ∀ h, 0 ≤ G h) {f g : RealTest}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hf0 : ∀ u, 0 ≤ f u) (hg0 : ∀ u, 0 ≤ g u) (A S : Finset Site) :
    a ^ 6 * (∑ h ∈ S, ∑ x ∈ A, f (latticePoint a x) * g (latticePoint a (x + h)) * G h) ≤
      ∫ σ, rawMagnetization a σ f * rawMagnetization a σ g ∂ν.toMeasure := by
  classical
  obtain ⟨R, hR⟩ := exists_box_of_hasCompactSupport ha hf
  obtain ⟨T, hT⟩ := exists_box_of_hasCompactSupport ha hg
  let A' := box R ∪ A
  let B' := box T ∪ (A ×ˢ S).image (fun p => p.1 + p.2)
  have hf' : ∀ x ∉ A', f (latticePoint a x) = 0 :=
    fun x hx => hR x fun h => hx (Finset.mem_union_left _ h)
  have hg' : ∀ y ∉ B', g (latticePoint a y) = 0 :=
    fun y hy => hT y fun h => hy (Finset.mem_union_left _ h)
  rw [integral_rawMagnetization_mul_eq_sum hmesh G hG A' B' hf' hg']
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.le _)
  rw [Finset.sum_comm]
  let weight (x y : Site) := f (latticePoint a x) * g (latticePoint a y) * G (y - x)
  have hw (x y : Site) : 0 ≤ weight x y :=
    mul_nonneg (mul_nonneg (hf0 _) (hg0 _)) (hG0 _)
  calc
    _ ≤ ∑ x ∈ A, ∑ y ∈ B', weight x y := by
      refine Finset.sum_le_sum fun x hx => ?_
      let translate := (Equiv.addLeft x).toEmbedding
      have hsub : S.map translate ⊆ B' := by
        intro y hy
        obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hy
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(x, h), Finset.mem_product.mpr ⟨hx, hh⟩, rfl⟩)
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := weight x) hsub
        (fun y _ _ => hw x y)
      rw [Finset.sum_map] at h
      simpa [weight, translate, add_sub_cancel_left] using h
    _ ≤ ∑ x ∈ A', ∑ y ∈ B', weight x y := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_union_right _ hx) ?_
      exact fun x _ _ => Finset.sum_nonneg fun y _ => hw x y

end ConstructiveQFT.Model.Ising3D.ScalingLimit
