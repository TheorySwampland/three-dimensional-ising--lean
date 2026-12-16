module

public import UniqueCFT.Lattice.Mixing.Physical
public import UniqueCFT.Lattice.Mixing.Unrestricted
public import UniqueCFT.Lattice.Signed.Statement
import UniqueCFT.Lattice.Observation.CellSupport
import NonzeroQFT.EuclideanCutoff
import Mathlib.Tactic.Linarith

/-!
# Matching physical and lattice radii

Round the center to the lattice and enlarge the inner radius and shrink
the outer radius by one mesh. Both radii still converge in physical
units. All comparisons are made along a given subsequence, before a
scaling dimension has been identified.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le latticeRadius axialCorrelation)
open scoped Topology

def innerRadius (a r : ℝ) : ℕ := ⌊(r + a) / a⌋₊
def outerRadius (a R : ℝ) : ℕ := ⌊(R - a) / a⌋₊

variable {b r R : ℝ} {i : Site} {o : Point 2}

theorem inner_site (hb : 0 < b) (hi : dist (latticePoint b i) o ≤ r) :
    latticeRadius (i - translationSite b o) ≤ innerRadius b r := by
  apply Nat.le_floor
  rw [le_div_iff₀' hb, ← Observation.site_distance hb]
  refine (dist_triangle_right _ _ o).trans (add_le_add hi ?_)
  rw [dist_eq_norm]
  exact norm_latticePoint_translationSite_sub_le hb o

theorem outer_site (hb : 0 < b) (hi : R ≤ dist (latticePoint b i) o) :
    outerRadius b R ≤ latticeRadius (i - translationSite b o) := by
  let j := translationSite b o
  have he : dist (latticePoint b j) o ≤ b := by
    rw [dist_eq_norm]
    exact norm_latticePoint_translationSite_sub_le hb o
  have h : (R - b) / b ≤ (latticeRadius (i - j) : ℝ) := by
    rw [div_le_iff₀' hb, ← Observation.site_distance hb, sub_le_iff_le_add]
    exact hi.trans ((dist_triangle _ (latticePoint b j) _).trans (add_le_add le_rfl he))
  exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast _)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

theorem tendsto_inner (ha : IsVanishingMesh a) (hr : 0 < r) :
    Tendsto (fun n => a n * (innerRadius (a n) r : ℝ)) atTop (𝓝 r) :=
  tendsto_floor_distance ha hr (by simpa using (ha.2.const_add r))

theorem tendsto_outer (ha : IsVanishingMesh a) (hR : 0 < R) :
    Tendsto (fun n => a n * (outerRadius (a n) R : ℝ)) atTop (𝓝 R) :=
  tendsto_floor_distance ha hR (by simpa using (ha.2.const_sub R))

theorem tendsto_axial (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r) (hR : 0 < R) :
    Tendsto (fun n => axialCorrelation ν (outerRadius (a n) R) /
        axialCorrelation ν (innerRadius (a n) r)) atTop (𝓝 (radial K R / radial K r)) := by
  refine (TwoPoint.tendsto_axial_quotient hμ hK hR hr
    (tendsto_outer hμ.1 hR) (tendsto_inner hμ.1 hr)).congr fun n => ?_
  rw [mul_div_cancel_left₀ _ (hμ.1.1 n).ne', mul_div_cancel_left₀ _ (hμ.1.1 n).ne',
    Nat.floor_natCast, Nat.floor_natCast]

theorem eventually_density (ν : CriticalState) :
    ∃ D : ℝ, 0 < D ∧ ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
      {K : CorrelationKernel}, IsSubsequentialScalingLimit ν p a μ →
      RepresentsSeparatedMoments μ K → ∀ {r R : ℝ}, 0 < r → 0 < R →
      ∀ᶠ n in atTop,
        IsingI.BoxHit.density ν (outerRadius (a n) R) /
          IsingI.BoxHit.density ν (innerRadius (a n) r) ≤ D * (radial K R / radial K r) := by
  obtain ⟨C, hC, hc⟩ := Mixing.exists_density_ratio_axial ν
  refine ⟨C * 2, by positivity, ?_⟩
  intro p a μ K hμ hK r R hr hR
  have hp := div_pos (TwoPoint.radial_pos hμ hK hR) (TwoPoint.radial_pos hμ hK hr)
  filter_upwards [Mixing.eventually_radius_pos hr (tendsto_inner hμ.1 hr),
    Mixing.eventually_radius_pos hR (tendsto_outer hμ.1 hR),
    (tendsto_axial hμ hK hr hR).eventually_le_const
      (show radial K R / radial K r < 2 * (radial K R / radial K r) by linarith)]
    with n hi ho hh
  rw [mul_assoc]
  exact (hc _ _ hi ho).trans (mul_le_mul_of_nonneg_left hh hC.le)

end UniqueCFT.Signed

end
