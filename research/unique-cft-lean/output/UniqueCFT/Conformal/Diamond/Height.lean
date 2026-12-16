module

public import UniqueCFT.Conformal.Diamond.HeightCoordinate
public import UniqueCFT.Conformal.Diamond.WeakLimit
public import UniqueCFT.Conformal.Diamond.Translation

/-! Recovering the linear dependence of the slope on the diamond axis.
First take real scalar probes and use the shared height representation.
Then put the probes back together on the same patch of axes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open MeasureTheory Set Filter QFTInfra.Foundation
open scoped Topology

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- Inverse-length affine formulas without any linearity in the axis.
The two ends use the same slope at the same base point. -/
def AxisAffine (U : Set (Point 2)) (L : ℝ) (K : Point 2 → Point 2 → E)
    (D : E) (P : Point 2 →ₗ[ℝ] E) (q : Point 2 → Point 2 → E) : Prop :=
  ∀ x n : Point 2, n ∈ U → minkowski n n = 1 → ∀ l : ℝ, 0 < l → L < l →
    K x (l • n) = D - P x - (2/l) • q n x ∧
    K x (l • n) = -D + P (x + l • n) - (2/l) • q n (x + l • n)

/-- All large proper lengths and nearby axes are read from one finite
height window. Its cutoff and measure may depend on the base point and
on the scalar probe. -/
def HeightReading (U : Set (Point 2)) (K : Point 2 → Point 2 → E)
    (D : E) (P : Point 2 →ₗ[ℝ] E) (x : Point 2) (φ : E →ₗ[ℝ] ℝ) : Prop :=
  ∃ (μ : Measure (Point 2)) (b : ℝ), IsFiniteMeasure μ ∧
    (∀ᵐ ω ∂μ, admissible ω) ∧
    ∀ n ∈ U, minkowski n n = 1 → ∀ l : ℝ, 0 < l → b < l →
      μ.real {ω | 0 < ω 0 ∧ ω 0 ≤ angular ω n / l} = φ (D - P x - K x (l • n))

variable {U : Set (Point 2)} {L : ℝ} {K : Point 2 → Point 2 → E}
    {D : E} {P : Point 2 →ₗ[ℝ] E} {q : Point 2 → Point 2 → E}
    {F : ι → E →ₗ[ℝ] ℝ}

/-- Approximation of a scalar slope by linear functionals. -/
theorem AxisAffine.linear_approximation (ha : AxisAffine U L K D P q) (hu : U ∈ 𝓝 time)
    {x : Point 2} {φ : E →ₗ[ℝ] ℝ} (hr : HeightReading U K D P x φ) :
    ∃ T : ℝ → Point 2 →ₗ[ℝ] ℝ, ∀ n ∈ {n | n ∈ U ∩ smallPatch ∧ minkowski n n = 1},
      Tendsto (fun t => T t n) atTop (𝓝 (φ (q n x))) := by
  obtain ⟨μ, b, hμ, hω, h⟩ := hr
  let c := max 1 (max b L)
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  have ht (n : Point 2) (hn : n ∈ U) (hn' : minkowski n n = 1) (s : ℝ) (hs : c < s) :
      μ.real {ω | s ≤ heightRay ω n} = 2 * φ (q n x) / s := by
    have hs₀ := hc.trans hs
    have hb : max b L < s := lt_of_le_of_lt (le_max_right _ _) hs
    rw [heightRay_tail hω n hs₀, h n hn hn' s hs₀ ((le_max_left _ _).trans_lt hb),
      (ha x n hn hn' s hs₀ ((le_max_right _ _).trans_lt hb)).1, sub_sub_cancel,
      map_smul, smul_eq_mul]
    ring
  have hd (v : Point 2) : ∃ a : ℝ, 0 ≤ a ∧
      ∀ᵐ ω ∂μ, |heightRay ω v| ≤ a * heightRay ω time :=
    ⟨|v 0| + |v 1| + |v 2|, by positivity, hω.mono fun _ hw => heightRay_bound hw v⟩
  obtain ⟨T, hT⟩ := linear_approximation_of_height
    (S := {n | n ∈ U ∩ smallPatch ∧ minkowski n n = 1}) (Q := fun n => 2 * φ (q n x))
    measurable_heightRay (measurable_heightRay time) hd hc two_pos
    (ht time (mem_of_mem_nhds hu) (by simp)) (fun n hn => ht n hn.1.1 hn.2)
    (fun _ hn => hω.mono fun _ hw => heightRay_small hw hn.1.2)
  refine ⟨fun t => (2 : ℝ)⁻¹ • T t, fun n hn => ?_⟩
  simpa only [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using
    (hT n hn).const_mul (2 : ℝ)⁻¹

/-- The common height representation supplies the full linear map
required by the finite-difference argument. -/
theorem AxisAffine.endpoint (ha : AxisAffine U L K D P q) (hu : U ∈ 𝓝 time)
    (hs : Separates F) (hr : ∀ x i, HeightReading U K D P x (F i)) :
    ∃ Q : Point 2 →ₗ[ℝ] (Point 2 → E), Endpoint (U ∩ smallPatch) L K D P Q ∧
      ∀ n ∈ U ∩ smallPatch, minkowski n n = 1 → Q n = q n := by
  have he (x : Point 2) :
      ∃ A : Point 2 →ₗ[ℝ] E, ∀ n ∈ {n | n ∈ U ∩ smallPatch ∧ minkowski n n = 1},
        A n = q n x :=
    hs.linear_extension (q := fun n => q n x) (fun i => ha.linear_approximation hu (hr x i))
  choose A hA using he
  let Q := LinearMap.pi A
  have hQ (n : Point 2) (hn : n ∈ U ∩ smallPatch) (hn' : minkowski n n = 1) :
      Q n = q n := funext fun x => hA x n ⟨hn, hn'⟩
  refine ⟨Q, ?_, hQ⟩
  intro x n hn hn' l hl hl'
  rw [hQ n hn hn']
  exact ha x n hn.1 hn' l hl hl'

end UniqueCFT.Diamond
end
