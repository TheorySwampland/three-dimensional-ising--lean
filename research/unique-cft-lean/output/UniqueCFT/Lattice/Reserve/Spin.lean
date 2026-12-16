module

public import UniqueCFT.Lattice.Mixing.Unrestricted
public import UniqueCFT.Lattice.Sharp.Support
import UniqueCFT.Lattice.Observation.CellSupport
import NonzeroQFT.EuclideanCutoff

/-!
# Lower bound on two nonnegative critical spin readings

A fixed separation factor makes the relative mixing error at most one half.
After choosing this factor, the inner physical radius can be chosen once
for every sufficiently fine mesh, independently of the exterior support.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Reserve

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius translationSite norm_latticePoint_translationSite_sub_le)

def Lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F H : Ω → ℝ) : Prop :=
  (∫ σ, F σ ∂μ) * (∫ σ, H σ ∂μ) ≤ 2 * (∫ σ, F σ * H σ ∂μ)

theorem exists_lower (ν : CriticalState) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ S T : Finset Site, (∀ x ∈ S, latticeRadius (x - o) ≤ r) →
        (∀ x ∈ T, R ≤ latticeRadius (x - o)) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, 0 ≤ F σ) → (∀ σ, 0 ≤ H σ) → Lower ν.val.toMeasure F H := by
  obtain ⟨a, C, ha, _, he⟩ := exists_unrestricted_exterior ν
  obtain ⟨b, _, hc⟩ := exists_density_cost_le_half ν C
  refine ⟨max a b, ha.trans (le_max_left _ _), ?_⟩
  intro o r R hr hR S T hS hT F H lf lh hF hH
  have h := he o r R hr ((Nat.mul_le_mul_right r (le_max_left _ _)).trans hR)
    S T hS hT F H lf lh 0 (Or.inl rfl)
  rw [Real.rpow_zero, mul_one] at h
  have hb := h.mono (hc r R hr ((Nat.mul_le_mul_right r (le_max_right _ _)).trans hR))
  rw [spin_mixing_iff ν lf lh] at hb
  simp only [abs_of_nonneg (hF _), abs_of_nonneg (hH _)] at hb
  unfold Lower
  linarith only [(abs_le.mp hb).1]

/-- Every finite exterior reading is allowed, with no dependence on its diameter. -/
theorem exists_physical_lower (ν : CriticalState) (z : Point 2) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ {a : ℝ}, 0 < a → a ≤ r →
      ∀ S T : Finset Site, (∀ x ∈ S, dist (latticePoint a x) z ≤ r) →
        (∀ x ∈ T, R ≤ dist (latticePoint a x) z) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T H →
        (∀ σ, 0 ≤ F σ) → (∀ σ, 0 ≤ H σ) → Lower ν.val.toMeasure F H := by
  obtain ⟨b, hb, he⟩ := exists_lower ν
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  let r := R / (4 * b)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r * (4 * b) = R := div_mul_cancel₀ _ (by positivity)
  have hsmall : 2 * r ≤ R := by nlinarith only [hr', hr, hb']
  refine ⟨r, hr, by linarith, ?_⟩
  intro a ha har S T hS hT
  let o := translationSite a z
  let m := ⌊(2 * r) / a⌋₊
  have ho : dist (latticePoint a o) z ≤ a := by
    rw [dist_eq_norm]
    exact norm_latticePoint_translationSite_sub_le ha _
  have hm : 0 < m := Nat.floor_pos.mpr ((le_div_iff₀ ha).mpr (by linarith))
  refine he o m (b * m) hm le_rfl S T ?_ ?_
  · intro x hx
    apply Nat.le_floor
    rw [le_div_iff₀' ha, ← Observation.site_distance ha]
    have h := dist_triangle (latticePoint a x) z (latticePoint a o)
    rw [dist_comm z] at h
    linarith only [h, ho, hS x hx, har]
  · intro x hx
    have hm' : a * (m : ℝ) ≤ 2 * r := (le_div_iff₀' ha).mp (Nat.floor_le (by positivity))
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
    apply le_of_mul_le_mul_left _ ha
    rw [mul_left_comm, ← Observation.site_distance ha]
    have h := dist_triangle (latticePoint a x) (latticePoint a o) z
    linarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg b), h, ho,
      har, hsmall, hr', hT x hx]

end UniqueCFT.Coupling.Reserve

end
