module

public import UniqueCFT.Lattice.Report.Response.Compact
public import UniqueCFT.Lattice.Report.Response.Direction
public import UniqueCFT.Lattice.Report.Response.Remote
import NonzeroQFT.SelectionGibbs
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A common magnetic functional from the critical free state. We use
one cluster limit at infinity for all local observables simultaneously.
No uniqueness of that limit is used for nondegeneracy of the bit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response

open Filter MeasureTheory Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Topology

variable {ν : CriticalState} {L : Functional} {K : ℝ}

/-- The functional is an actual cluster limit of normalized distant-spin
correlations and satisfies a uniform bound at every lattice scale. -/
structure Magnetic (ν : CriticalState) (L : Functional) (K : ℝ) : Prop where
  positive : 0 < K
  spin : ∀ x, L (fun σ => spinValue σ x) = 1
  bound : ∀ n : ℕ, 0 < n → ∀ F, SpinLocal (box n) F →
    |L F| ≤ K / Real.sqrt (axialCorrelation ν n) * (∫ σ, |F σ| ∂ν.val.toMeasure)
  cluster : ∃ u : Ultrafilter Site, Tendsto latticeRadius u atTop ∧
    ∀ S : Finset Site, ∀ F, SpinLocal S F → Tendsto (fun y => ratio ν y F) u (𝓝 (L F))

private theorem integrable_pair (ν : CriticalState) (y : Site) (F : localSpace) :
    Integrable (fun σ => F.val σ * spinValue σ y) ν.val.toMeasure := by
  obtain ⟨S,h⟩ := F.property
  exact (((h.mono (Finset.subset_union_left (s₂ := {y}))).mul
    ((spin_local y).mono Finset.subset_union_right))).integrable _

def distant (ν : CriticalState) (y : Site) : localSpace →ₗ[ℝ] ℝ where
  toFun F := ratio ν y F.val
  map_add' F G := by
    change (∫ σ, (F.val σ + G.val σ) * spinValue σ y ∂ν.val.toMeasure) /
      spinCorrelation ν y = ratio ν y F.val + ratio ν y G.val
    simp only [add_mul, integral_add (integrable_pair ν y F) (integrable_pair ν y G), add_div, ratio]
  map_smul' t F := by
    change (∫ σ, (t * F.val σ) * spinValue σ y ∂ν.val.toMeasure) /
      spinCorrelation ν y = t * ratio ν y F.val
    simp only [mul_assoc, integral_const_mul, mul_div_assoc, ratio]

private theorem exists_remote_filter :
    ∃ u : Ultrafilter Site, Tendsto latticeRadius u atTop := by
  let y (n : ℕ) : Site := Pi.single 0 (n : ℤ)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  refine ⟨u.map y, ?_⟩
  rw [Ultrafilter.coe_map]
  apply tendsto_map'_iff.mpr
  refine Tendsto.mono_left ?_ (Ultrafilter.of_le _)
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro n
  have h := IsingI.Harnack.coord_bound (y n) 0
  change n ≤ latticeRadius (y n)
  simpa only [y,Pi.single_eq_same,Int.natAbs_natCast] using h

/-- No determinant assumption is needed for existence of a calibration. -/
theorem exists_magnetic (ν : CriticalState) : ∃ (L : Functional) (K : ℝ), Magnetic ν L K := by
  obtain ⟨b,K,_,hk,hb⟩ := exists_ratio_bound ν
  obtain ⟨u,hu⟩ := exists_remote_filter
  have hbound (n : ℕ) (hn : 0 < n) (F : SpinConfiguration → ℝ) (hF : SpinLocal (box n) F) :
      ∀ᶠ y in (u : Filter Site), |ratio ν y F| ≤
        K / Real.sqrt (axialCorrelation ν n) * (∫ σ, |F σ| ∂ν.val.toMeasure) :=
    (hu.eventually (eventually_ge_atTop (b*n + b*1))).mono fun y hy => hb n hn y hy _ hF
  have hlocal (F : localSpace) : ∃ C, ∀ᶠ y in (u : Filter Site), |distant ν y F| ≤ C := by
    obtain ⟨S,h⟩ := F.property
    obtain ⟨n,hs,hn⟩ := ((eventually_subset_box S).and (eventually_gt_atTop 0)).exists
    exact ⟨_, hbound n hn F.val (h.mono hs)⟩
  obtain ⟨L,hL⟩ := functional_of_bounded u (distant ν) hlocal
  have hlim (S : Finset Site) (F : SpinConfiguration → ℝ) (hf : SpinLocal S F) :
      Tendsto (fun y => ratio ν y F) u (𝓝 (L F)) := hL ⟨F,S,hf⟩
  refine ⟨L,K,hk,?_,?_,u,hu,hlim⟩
  · intro x
    apply tendsto_nhds_unique (hlim _ _ (spin_local x))
    apply (tendsto_relative_shift ν (y := id) hu x).congr
    intro y
    exact congrArg (· / spinCorrelation ν y) (ν.correlate x y).symm
  · intro n hn F hf
    exact le_of_tendsto (hlim _ _ hf).abs (hbound n hn _ hf)

theorem Magnetic.calibrated (h : Magnetic ν L K) {a r : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hr : r ≤ 1) :
    Calibrated ν r a K (gain ν a • L) := by
  apply Calibrated.restrict (R := 1) _ ha hr
  have hn : 0 < ⌊1/a⌋₊ := Nat.floor_pos.mpr ((one_le_div ha).mpr ha')
  constructor
  · intro i _
    exact show gain ν a * L (fun σ => spinValue σ i) = gain ν a by rw [h.spin,mul_one]
  · intro F hf
    change |gain ν a * L F| ≤ _
    rw [abs_mul, abs_of_pos (gain_pos ν a)]
    apply (mul_le_mul_of_nonneg_left (h.bound _ hn F hf) (gain_pos ν a).le).trans
    rw [← mul_assoc]
    exact le_of_eq (congrArg (· * _) (mul_div_cancel₀ K (gain_pos ν a).ne'))

end UniqueCFT.Report.Response
end
