module

public import UniqueCFT.Conformal.Diamond.Height

/-! From a scalar quadratic law on each timelike line to the two endpoint
formulas on a common domain. The cone intercept is identified by a limit.
One fixed finite length then recovers the slope simultaneously for all
scalar probes, without assuming their individual coefficients are linear. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation Filter
open scoped Topology

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- The reading on each boosted time line is the quadratic formula
obtained from the two cap identities. -/
def AxisQuadratic (U : Set (Point 2)) (L : ℝ) (K : Point 2 → Point 2 → E)
    (F : ι → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ i x n, n ∈ U → minkowski n n = 1 → ∃ p b c : ℝ, ∀ T l : ℝ, L < l →
    F i (K (x + T • n) (l • n)) =
      -2 * (p*T^2 + b*T + c) / l - (2*p*T + b)

/-- Exhaustion of the future cone identifies the intercept. Only weak
convergence in the given separating family is needed. -/
def ConeLimit (U : Set (Point 2)) (K : Point 2 → Point 2 → E)
    (D : E) (P : Point 2 →ₗ[ℝ] E) (F : ι → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ i x n, n ∈ U → minkowski n n = 1 →
    Tendsto (fun l : ℝ => F i (K x (l • n))) atTop (𝓝 (F i (D - P x)))

/-- Recover a direction-dependent coefficient by comparing with the
cone at one fixed admissible proper length. -/
def slope (L : ℝ) (K : Point 2 → Point 2 → E) (D : E) (P : Point 2 →ₗ[ℝ] E)
    (n x : Point 2) : E :=
  ((max L 0 + 1) / 2) • (D - P x - K x ((max L 0 + 1) • n))

variable {U : Set (Point 2)} {L : ℝ} {K : Point 2 → Point 2 → E}
    {D : E} {P : Point 2 →ₗ[ℝ] E} {F : ι → E →ₗ[ℝ] ℝ}

private theorem cone_coefficients (hl : ConeLimit U K D P F) {i : ι} {x n : Point 2}
    (hn : n ∈ U) (hn' : minkowski n n = 1) {p b c : ℝ}
    (hq : ∀ T l : ℝ, L < l → F i (K (x + T • n) (l • n)) =
      -2 * (p*T^2 + b*T + c) / l - (2*p*T + b)) (T : ℝ) :
    F i (D - P (x + T • n)) = -(2*p*T + b) ∧
      F i (slope L K D P n (x + T • n)) = p*T^2 + b*T + c := by
  have hi : F i (D - P (x + T • n)) = -(2*p*T + b) := by
    have ht : Tendsto (fun l : ℝ => -2 * (p*T^2 + b*T + c) / l - (2*p*T + b))
        atTop (𝓝 (-(2*p*T + b))) := by
      simpa only [zero_sub, id_eq] using
        ((tendsto_const_nhds (x := -2 * (p*T^2 + b*T + c))).div_atTop
          (tendsto_id (α := ℝ))).sub_const (2*p*T + b)
    refine tendsto_nhds_unique (hl i (x + T • n) n hn hn') (ht.congr' ?_)
    filter_upwards [eventually_gt_atTop L] with l h
    exact (hq T l h).symm
  have ht : L < max L 0 + 1 := (le_max_left _ _).trans_lt (lt_add_one _)
  have ht' : 0 < max L 0 + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨hi, ?_⟩
  rw [slope, map_smul, map_sub, hi, hq T _ ht, smul_eq_mul]
  field_simp
  ring

/-- The upper slope at the far endpoint agrees with the lower slope
read there. Both follow from one quadratic polynomial on the line. -/
theorem AxisQuadratic.affine (ha : AxisQuadratic U L K F) (hs : Separates F)
    (hl : ConeLimit U K D P F) : AxisAffine U L K D P (slope L K D P) := by
  intro x n hn hn' l hpos hL
  have hv (i : ι) :
      F i (K x (l • n)) = F i (D - P x - (2/l) • slope L K D P n x) ∧
      F i (K x (l • n)) = F i (-D + P (x+l • n) - (2/l) • slope L K D P n (x + l • n)) := by
    obtain ⟨p, b, c, hq⟩ := ha i x n hn hn'
    obtain ⟨hi, hh⟩ := cone_coefficients hl hn hn' hq 0
    obtain ⟨hi', hh'⟩ := cone_coefficients hl hn hn' hq l
    have hk := hq 0 l hL
    simp only [zero_smul, add_zero] at hi hh hk
    rw [hk, map_sub, hi, map_smul, hh, smul_eq_mul, map_sub,
      neg_add_eq_sub, ← neg_sub (D) (P (x + l • n)), map_neg, hi', map_smul, hh', smul_eq_mul]
    constructor <;> field_simp <;> ring
  exact ⟨hs _ _ fun i => (hv i).1, hs _ _ fun i => (hv i).2⟩

end UniqueCFT.Diamond
end
