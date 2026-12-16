module

public import UniqueCFT.Conformal.ObservationBoundRangeGeometry
public import UniqueCFT.Lattice.Observation.SpatialRange

/-!
The spatial visibility condition for two deformed microscopic arrays.
Only nonzero signal profiles are used. Independent deterministic masks,
different meshes and different normalizations are allowed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] ProfileSpace} {D I : Finset Site} {v : ↥D → E} {w : ↥I → E}
    {ν ν' : CriticalState} {p q : NormalizationTest} {a b Δ Δ' h k : ℝ}
    {P : Grid a} {Q : Grid b} {u u' : Point 2 → ℝ}

theorem SignalVectors.spatialCells (hv : SignalVectors ν p P u Δ h L v) :
    Gibbs.SpatialCells L v := by
  intro i j hij
  filter_upwards [hv i, hv j] with x hx hy
  rw [hx, hy]
  by_cases hi : P.site (specialMap (timeParameter h) x) = i.val
  · have hj : P.site (specialMap (timeParameter h) x) ≠ j.val :=
      fun he => hij (Subtype.ext (hi.symm.trans he))
    right
    simp [siteProfile, hj]
  · left
    simp [siteProfile, hi]

private theorem profile_site {i : Site} {x : Point 2}
    (hx : siteProfile ν p P u Δ h i x ≠ 0) :
    u x ≠ 0 ∧ P.site (specialMap (timeParameter h) x) = i := by
  constructor
  · intro he
    exact hx (by simp [siteProfile, he])
  · by_contra he
    exact hx (by simp [siteProfile, he])

theorem SignalVectors.common_point (hv : SignalVectors ν p P u Δ h L v)
    (hw : SignalVectors ν' q Q u' Δ' k L w) {i : ↥D} {j : ↥I}
    (hc : Gibbs.sharesSupport volume (L (v i)) (L (w j))) :
    ∃ x, (u x ≠ 0 ∧ P.site (specialMap (timeParameter h) x) = i.val) ∧
      (u' x ≠ 0 ∧ Q.site (specialMap (timeParameter k) x) = j.val) := by
  by_contra hn
  apply hc
  filter_upwards [hv i, hw j] with x hx hy
  rw [hx, hy]
  by_cases h₁ : siteProfile ν p P u Δ h i.val x = 0
  · exact Or.inl h₁
  exact Or.inr (by_contra fun h₂ => hn ⟨x, profile_site h₁, profile_site h₂⟩)

/-- Visibility from uniform upper and lower bounds for the local lengths.
The two extra mesh spacings are due to rounding at each pair of sites. -/
theorem SignalVectors.spatialRange (hv : SignalVectors ν p P u Δ h L v)
    (hw : SignalVectors ν' q Q u' Δ' k L w) (ha : 0 < a) (hb : 0 < b)
    (hv' : ∀ x, u x ≠ 0 → 0 < specialDenom (timeParameter h) x ∧
      specialDenom (timeParameter h) x ≤ 2)
    (hw' : ∀ x, u' x ≠ 0 → 1 / 2 ≤ specialDenom (timeParameter k) x)
    {s t : ℝ} (hst : 2 * b + 8 * (2 * a + a * s) ≤ b * t) :
    Gibbs.SpatialRange L v w s t := by
  intro i j hij m n him hjn
  obtain ⟨x, ⟨hu, hx⟩, ⟨hu', hx'⟩⟩ := hv.common_point hw him
  obtain ⟨y, ⟨hy, he⟩, ⟨hy', he'⟩⟩ := hv.common_point hw hjn
  have hd := specialMap_distance_le (hv' _ hy).1 (hv' _ hu).1
    (hv' _ hy).2 (hv' _ hu).2 (hw' _ hy') (hw' _ hu')
  have hbound := sampling_distance P Q ha hb hd
  rw [he', hx', he, hx] at hbound
  apply (mul_le_mul_iff_right₀ hb).mp
  exact hbound.trans (le_trans (by gcongr) hst)

/-- In the admissible small-parameter regime on the observation cube,
regularity of both local length factors is automatic. -/
theorem SignalVectors.spatialRange_cube (hv : SignalVectors ν p P u Δ h L v)
    (hw : SignalVectors ν' q Q u' Δ' k L w) (ha : 0 < a) (hb : 0 < b)
    {r : ℝ} (hr : 0 ≤ r) (hh : |h| * r ≤ 1 / 8) (hk : |k| * r ≤ 1 / 8)
    (hu : ∀ x, u x ≠ 0 → ‖x‖ ≤ r) (hu' : ∀ x, u' x ≠ 0 → ‖x‖ ≤ r)
    {s t : ℝ} (hst : 2 * b + 8 * (2 * a + a * s) ≤ b * t) :
    Gibbs.SpatialRange L v w s t := by
  refine hv.spatialRange hw ha hb ?_ ?_ hst
  · intro x hx
    have he := time_denominator_bounds hr hh (hu x hx)
    exact ⟨lt_of_lt_of_le (by norm_num) he.1, he.2⟩
  · exact fun x hx => (time_denominator_bounds hr hk (hu' x hx)).1

end UniqueCFT.Observation.Spin
end
