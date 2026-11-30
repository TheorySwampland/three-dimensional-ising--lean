module

public import NonzeroQFT.JointMeasureRadonNikodym
public import NonzeroQFT.HankelPacket

/-! Uniform separation of localized insertion points, including mirror images and translations. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- A common perturbation radius keeps all the points of an injective configuration
in a single bounded region with a positive lower bound on pairwise distances. -/
theorem exists_separatedConfigRegion_ball {n : ℕ} (x : Config 2 n) (hx : Function.Injective x) :
    ∃ η > (0 : ℝ), ∃ (R : ℕ) (δ : ℝ), 0 < δ ∧ ∀ y : Config 2 n,
      (∀ i, dist (y i) (x i) ≤ η) → y ∈ separatedConfigRegion n R δ := by
  have hmem : x ∈ {y : Config 2 n | Function.Injective y} := hx
  rw [injective_iUnion_separatedConfigRegion] at hmem
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_separatedConfigRegion ..).mem_nhds hk)
  exact ⟨η, hη, k + 1, 1 / (k + 1 : ℝ), by positivity, fun _ h =>
    hsub (Metric.mem_closedBall.mpr ((dist_pi_le_iff hη.le).mpr h))⟩

/-- A reflected probe is supported in the ball enlarged by the inverse reflection's
operator norm and centered at the inverse image of its original center. -/
theorem FieldMirror.support_reflectTest_subset_closedBall (m : FieldMirror) {f : RealTest}
    {x : Point 2} {ε : ℝ} (hf : Function.support f ⊆ Metric.closedBall x ε) :
    Function.support (m.reflectTest f) ⊆
      Metric.closedBall (m.reflect.symm x) (‖m.reflect.symm.toContinuousLinearMap‖ * ε) := by
  intro y hy
  have hxy := Metric.mem_closedBall.mp (hf (show m.reflect y ∈ Function.support f from hy))
  have hLip := m.reflect.symm.toContinuousLinearMap.lipschitzWith.dist_le_mul (m.reflect y) x
  apply Metric.mem_closedBall.mpr
  exact (show dist y (m.reflect.symm x) ≤ ‖m.reflect.symm.toContinuousLinearMap‖ * dist (m.reflect y) x
    by simpa using hLip).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg _))

/-- Translating a probe translates its supporting ball by the same vector. -/
theorem support_shiftProbe_subset_closedBall (w : Point 2) {f : RealTest} {x : Point 2} {ε : ℝ}
    (hf : Function.support f ⊆ Metric.closedBall x ε) :
    Function.support (shiftProbe w f) ⊆ Metric.closedBall (x + w) ε := by
  intro y hy
  have h := Metric.mem_closedBall.mp (hf (show y - w ∈ Function.support f from hy))
  rw [Metric.mem_closedBall, dist_eq_norm]
  simpa only [dist_eq_norm, sub_sub, add_comm x w] using h

/-- Compactly localized probes and their reflected copies share a separated region
whenever their centers and reflected centers form an injective configuration. -/
theorem exists_separated_reflected_product_tsupport (m : FieldMirror) {n : ℕ} (x : Config 2 n)
    (hx : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) x)) :
    ∃ η > (0 : ℝ), ∃ (R : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (f : Fin n → RealTest),
      (∀ i, Function.support (f i) ⊆ Metric.closedBall (x i) η) →
      tsupport (fun y : Config 2 (n + n) =>
        ∏ j, (Fin.append (fun i => m.reflectTest (f i)) f j) (y j)) ⊆
          separatedConfigRegion (n + n) R δ := by
  obtain ⟨r, hr, R, δ, hδ, hregion⟩ :=
    exists_separatedConfigRegion_ball (Fin.append (fun i => m.reflect.symm (x i)) x) hx
  let L := ‖m.reflect.symm.toContinuousLinearMap‖
  let η := r / (1 + L)
  have hL : 0 ≤ L := norm_nonneg _
  have hη : 0 < η := div_pos hr (by positivity)
  have hrη : η * (1 + L) = r := div_mul_cancel₀ _ (by positivity : 1 + L ≠ 0)
  have hηr : η ≤ r := by nlinarith [mul_nonneg hη.le hL]
  have hLη : L * η ≤ r := by nlinarith
  refine ⟨η, hη, R, δ, hδ, fun f hf => ?_⟩
  have hball : Metric.closedBall (Fin.append (fun i => m.reflect.symm (x i)) x) r ⊆
      separatedConfigRegion (n + n) R δ :=
    fun y hy => hregion y ((dist_pi_le_iff hr.le).mp (Metric.mem_closedBall.mp hy))
  apply Set.Subset.trans _ hball
  apply closure_minimal _ Metric.isClosed_closedBall
  intro y hy
  apply Metric.mem_closedBall.mpr
  apply (dist_pi_le_iff hr.le).mpr
  have hcoord := Finset.prod_ne_zero_iff.mp (show
    (∏ j, (Fin.append (fun i => m.reflectTest (f i)) f j) (y j)) ≠ 0 from hy)
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · have h := hcoord (Fin.castAdd n i) (Finset.mem_univ _)
    simp only [Fin.append_left] at h ⊢
    exact (Metric.mem_closedBall.mp (m.support_reflectTest_subset_closedBall (hf i) h)).trans hLη
  · have h := hcoord (Fin.natAdd n i) (Finset.mem_univ _)
    simp only [Fin.append_right] at h ⊢
    exact (Metric.mem_closedBall.mp (hf i h)).trans hηr

/-- Pointwise support form of the common separated-region estimate. -/
theorem exists_separated_reflected_product_support (m : FieldMirror) {n : ℕ} (x : Config 2 n)
    (hx : Function.Injective (Fin.append (fun i => m.reflect.symm (x i)) x)) :
    ∃ η > (0 : ℝ), ∃ (R : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (f : Fin n → RealTest),
      (∀ i, Function.support (f i) ⊆ Metric.closedBall (x i) η) →
      Function.support (fun y : Config 2 (n + n) =>
        ∏ j, (Fin.append (fun i => m.reflectTest (f i)) f j) (y j)) ⊆
          separatedConfigRegion (n + n) R δ := by
  obtain ⟨η, hη, R, δ, hδ, h⟩ := exists_separated_reflected_product_tsupport m x hx
  exact ⟨η, hη, R, δ, hδ, fun f hf => Set.Subset.trans subset_closure (h f hf)⟩

/-- Uniform localization for a translated cluster and its reflected copy. The support
hypothesis uses the centers before translation. -/
theorem exists_separated_shifted_reflected_product_support (m : FieldMirror) {n : ℕ}
    (x : Config 2 n) (w : Point 2)
    (hx : Function.Injective (Fin.append (fun i => m.reflect.symm (x i + w)) (fun i => x i + w))) :
    ∃ η > (0 : ℝ), ∃ (R : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (f : Fin n → RealTest),
      (∀ i, Function.support (f i) ⊆ Metric.closedBall (x i) η) →
      Function.support (fun y : Config 2 (n + n) =>
        ∏ j, (Fin.append (fun i => m.reflectTest (shiftProbe w (f i)))
          (fun i => shiftProbe w (f i)) j) (y j)) ⊆ separatedConfigRegion (n + n) R δ := by
  obtain ⟨η, hη, R, δ, hδ, h⟩ := exists_separated_reflected_product_support m (fun i => x i + w) hx
  exact ⟨η, hη, R, δ, hδ, fun f hf => h (fun i => shiftProbe w (f i))
    (fun i => support_shiftProbe_subset_closedBall w (hf i))⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
