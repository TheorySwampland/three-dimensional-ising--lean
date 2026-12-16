module

public import UniqueCFT.Conformal.ObservationBoundRangeScale
public import UniqueCFT.Lattice.Overlap.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Spatial coefficients in a physical window of width r. Each amplitude
already includes the factor r^(3/2 − Δ), leaving the power r^Δ for
comparison with the lattice normalization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory QFTInfra.Foundation Sampling Overlap
open QFTModel.Ising3D hiding latticePoint
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation latticePoint)
open scoped RealInnerProductSpace Topology

variable {M r Δ H K : ℝ} {D : Finset Site} {ν : CriticalState} {p : NormalizationTest}
    {P : Grid M⁻¹} {A : Point 2 → ℝ} {F : Point 2 → Point 2} {U : Set (Point 2)}
    {μ : Measure (Point 2)}

/-- A coefficient in coordinates of the physical observation window.
The grid still reads the original physical image F x. -/
def cellProfile (ν : CriticalState) (p : NormalizationTest) (Δ r : ℝ) (P : Grid M⁻¹)
    (A : Point 2 → ℝ) (F : Point 2 → Point 2) (i : Site) (x : Point 2) : ℝ :=
  (normalization ν p M⁻¹)⁻¹ * (r ^ Δ * A x) * if P.site (F x) = i then 1 else 0

theorem cellProfile_ne {i : Site} {x : Point 2} (hx : cellProfile ν p Δ r P A F i x ≠ 0) :
    A x ≠ 0 ∧ P.site (F x) = i := by
  constructor
  · exact fun h => hx (by simp [cellProfile,h])
  · by_contra h
    exact hx (by simp [cellProfile,h])

theorem cellProfile_support (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ)
    (P : Grid M⁻¹) (F : Point 2 → Point 2) (D : Finset Site) (hr : 0 < r)
    (hU : ∀ᵐ x ∂μ, A x ≠ 0 → x ∈ U) :
    CellSupport μ U (fun x => r⁻¹ • F x) (r * M)
      (fun i : ↥D => cellProfile ν p Δ r P A F i.val) := by
  intro i
  filter_upwards [hU] with x hx
  intro hi
  obtain ⟨ha,hs⟩ := cellProfile_ne hi
  refine ⟨hx ha,?_⟩
  rw [← hs]
  have he (z : Site) : latticePoint (r * M)⁻¹ z = r⁻¹ • latticePoint M⁻¹ z := by
    ext k
    simp [latticePoint, mul_assoc, mul_left_comm]
  rw [he, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_inv]
  exact mul_le_mul_of_nonneg_left (P.close (F x)) (inv_nonneg.mpr hr.le)

/-- The square of the normalization ratio is the existing dose factor.
This identity holds even when the totalized inverse vanishes. -/
theorem cellProfile_factor (ν : CriticalState) (p : NormalizationTest) (Δ M : ℝ)
    (hr : 0 < r) :
    (|(normalization ν p M⁻¹)⁻¹ * r ^ Δ| *
      Real.sqrt (axialCorrelation ν ⌊r * M⌋₊)) ^ 2 = doseFactor ν p Δ r M⁻¹ := by
  rw [mul_pow,sq_abs,Real.sq_sqrt (axial_pos ν _).le,mul_pow,inv_pow,
    ← Real.rpow_mul_natCast hr.le]
  unfold doseFactor
  rw [div_inv_eq_mul, div_eq_mul_inv]
  push_cast
  rw [mul_comm Δ (2:ℝ)]
  ring

theorem cellProfile_bound (P : Grid M⁻¹) (F : Point 2 → Point 2) (hr : 0 < r)
    (hf : doseFactor ν p Δ r M⁻¹ ≤ K) {x : Point 2} (hx : |A x| ≤ H) (i : Site) :
    |cellProfile ν p Δ r P A F i x| ≤
      H * Real.sqrt K / Real.sqrt (axialCorrelation ν ⌊r * M⌋₊) := by
  have hH := (abs_nonneg _).trans hx
  have hq := Real.sqrt_pos.mpr (axial_pos ν (r * M))
  have hk := (cellProfile_factor ν p Δ M hr).trans_le hf
  have hroot := Real.le_sqrt_of_sq_le hk
  rw [cellProfile]
  split
  · rw [mul_one, ← mul_assoc, abs_mul, le_div_iff₀ hq, mul_comm _ |A x|, mul_assoc]
    exact mul_le_mul hx hroot (mul_nonneg (abs_nonneg _) hq.le) hH
  · rw [mul_zero, abs_zero]
    exact div_nonneg (mul_nonneg hH (Real.sqrt_nonneg _)) hq.le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ} {v : ↥D → E}

/-- An arbitrary finite-dimensional realization, including embeddings of
the restricted and extended observation spaces. -/
def CellVectors (ν : CriticalState) (p : NormalizationTest) (Δ r : ℝ) (P : Grid M⁻¹)
    (A : Point 2 → ℝ) (F : Point 2 → Point 2) (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (v : ↥D → E) : Prop :=
  ∀ i, ⇑(L (v i)) =ᵐ[μ] cellProfile ν p Δ r P A F i.val

theorem CellVectors.orthogonal (h : CellVectors ν p Δ r P A F L v) :
    Signal.Orthogonal v := by
  intro i j hij
  rw [inner_profiles (h i) (h j)]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hi : cellProfile ν p Δ r P A F i.val x = 0
  · exact mul_eq_zero_of_left hi _
  exact mul_eq_zero_of_right _ (by
    by_contra hj
    exact hij (Subtype.ext ((cellProfile_ne hi).2.symm.trans (cellProfile_ne hj).2)))

theorem CellVectors.dose (h : CellVectors ν p Δ r P A F L v)
    (hr : 0 < r) (hM : 0 < M) (hm : μ ≤ volume)
    (hf : doseFactor ν p Δ r M⁻¹ ≤ K) (hA : ∀ᵐ x ∂μ, |A x| ≤ H)
    (hU : ∀ᵐ x ∂μ, A x ≠ 0 → x ∈ U)
    {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ x ∈ U, ∀ y ∈ U, ‖y - x‖ ≤ B * ‖r⁻¹ • F y - r⁻¹ • F x‖)
    (i : ↥D) :
    ‖v i‖ ^ 2 ≤ profileCost B (H * Real.sqrt K) / varianceScale ν (r * M) := by
  apply (cellProfile_support ν p Δ P F D hr hU).dose (mul_pos hr hM) hm hB hF _ h i
  exact fun j => hA.mono fun _ hx => cellProfile_bound P F hr hf hx j.val

variable {N s Δ' : ℝ} {Q : Grid N⁻¹} {A' : Point 2 → ℝ} {G : Point 2 → Point 2}
    {I : Finset Site} {w : ↥I → E} {q : NormalizationTest}

theorem CellVectors.common (h : CellVectors ν p Δ r P A F L v)
    (h' : CellVectors ν q Δ' s Q A' G L w)
    (hr : 0 < r) (hs : 0 < s) (hU : ∀ᵐ x ∂μ, A x ≠ 0 → x ∈ U) :
    CommonCell v w U (fun x => r⁻¹ • F x) (fun x => s⁻¹ • G x) (r*M) (s*N) := by
  refine commonCell_of_inner (fun i k => inner_profiles (h i) (h' k))
    (cellProfile_support ν p Δ P F D hr hU) ?_
  have hg := cellProfile_support ν q Δ' Q G I hs
    (μ := μ) (A := A') (U := Set.univ) (.of_forall fun _ _ => Set.mem_univ _)
  exact fun i => (hg i).mono fun _ hx hi => (hx hi).2

/-- Every scale above a fixed cutoff is admissible at once. -/
theorem CellVectors.range (h : CellVectors ν p Δ r P A F L v)
    (h' : CellVectors ν q Δ' s Q A' G L w)
    (hr : 0 < r) (hs : 0 < s) (hU : ∀ᵐ x ∂μ, A x ≠ 0 → x ∈ U)
    {B l τ : ℝ} (hB : 0 ≤ B)
    (hFG : ∀ x ∈ U, ∀ y ∈ U, ‖s⁻¹ • G y - s⁻¹ • G x‖ ≤ B * ‖r⁻¹ • F y - r⁻¹ • F x‖)
    (hl : 2 + 4 * B ≤ l) (hτ : 0 < τ) (hm : 1 ≤ τ * (r*M)) (hn : 1 ≤ τ * (s*N))
    (u : ℝ) (hu : τ ≤ u) :
    InteractionRange v w (u * (r*M)) (l * (u * (s*N))) := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hm) hτ.le
  have hp' := pos_of_mul_pos_right (zero_lt_one.trans_le hn) hτ.le
  exact (h.common h' hr hs hU).interactionRange hB hFG hl (hτ.trans_le hu)
    (hm.trans (mul_le_mul_of_nonneg_right hu hp.le))
    (hn.trans (mul_le_mul_of_nonneg_right hu hp'.le))

end UniqueCFT.Observation.Spin
end
