module

public import UniqueCFT.Conformal.ObservationBoundChartGeometry
public import UniqueCFT.Conformal.ObservationBoundSignal
public import UniqueCFT.Observation.SpatialFamilyAppend

/-! Finite local signal spaces for the aligned observation. Each window
contains the restrictions of all global profiles as well as the five
local models. Local mirror closure includes the masked directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)

/-- Site coefficient in the local chart, in physical coordinates. -/
def chartSiteProfile (n : ℕ) (c : G.CellIndex) (j : Fin 5) (z : ↥(G.sites n)) (x : Point 2) : ℝ :=
  (normalization ν p (G.m n : ℝ)⁻¹)⁻¹ *
    (G.dose x * centeredDenom (G.centerAt c) (G.chartParameter c j) x ^ (-Δ)) *
      if (G.sampler n).site (centeredMap (G.centerAt c) (G.chartParameter c j) x) = z.val
      then 1 else 0

/-- At reference time, local and global site profiles agree pointwise. -/
theorem chartSiteProfile_zero (n : ℕ) (c : G.CellIndex) (z : ↥(G.sites n)) :
    G.chartSiteProfile n c 0 z =
      siteProfile ν p (G.sampler n) G.dose Δ 0 z.val := by
  funext x
  simp [chartSiteProfile, chartParameter, siteProfile, timeParameter, centeredDenom,
    centeredMap, specialMap, specialDenom, sqLength, add_sub_cancel]

theorem measurable_chartSiteProfile (n : ℕ) (c : G.CellIndex) (j : Fin 5)
    (z : ↥(G.sites n)) : Measurable (G.chartSiteProfile n c j z) := by
  have hm : Measurable (centeredMap (G.centerAt c) (G.chartParameter c j)) := by
    unfold centeredMap specialMap specialDenom sqLength dotProduct
    fun_prop
  have hd : Measurable (centeredDenom (G.centerAt c) (G.chartParameter c j)) := by
    unfold centeredDenom specialDenom sqLength dotProduct
    fun_prop
  have hs := ((G.sampler n).measurable.comp hm) (measurableSet_singleton z.val)
  exact (measurable_const.mul (G.compactDose.measurable.mul (hd.pow_const _))).mul
    (Measurable.ite hs measurable_const measurable_const)

def restrictedFamily (n : ℕ) (c : G.CellIndex) :
    SpatialFamily (volume.restrict (G.chartWindow c)) (Option (Fin 3 × ↥(G.sites n))) where
  profile := (G.baseFamily n).profile
  mem i := ((G.baseFamily n).mem i).restrict _

namespace ChartBounds

variable {G : AlignedGrid ν p μ Δ f s} (hg : G.ChartBounds)

include hg in
theorem chartSiteProfile_memLp (n : ℕ) (c : G.CellIndex) (j : Fin 5) (z : ↥(G.sites n)) :
    MemLp (G.chartSiteProfile n c j z) 2 (volume.restrict (G.chartWindow c)) := by
  let d := centeredDenom (G.centerAt c) (G.chartParameter c j)
  have hd : Continuous d := by
    unfold d centeredDenom specialDenom sqLength dotProduct
    fun_prop
  have hc : ContinuousOn (fun x => d x ^ (-Δ)) (G.chartWindow c) := by
    intro x hx
    have hpos : 0 < d x := lt_of_lt_of_le (by norm_num) (hg.regular c j hx).1
    exact (hd.continuousAt.rpow_const (Or.inl hpos.ne')).continuousWithinAt
  have hk : IsCompact (G.chartWindow c) := isCompact_window _ _ _
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨C, hC⟩ := G.compactDose.bounded
  have : IsFiniteMeasure (volume.restrict (G.chartWindow c)) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  refine MemLp.of_bound (G.measurable_chartSiteProfile n c j z).aestronglyMeasurable
    (‖(normalization ν p (G.m n : ℝ)⁻¹)⁻¹‖ * (C * B)) ?_
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  rw [chartSiteProfile, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (by split <;> norm_num)).trans ?_
  rw [norm_mul, norm_mul, Real.norm_eq_abs (G.dose x)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hC x) (hB x hx) (norm_nonneg _)
    ((abs_nonneg _).trans (hC x))) (norm_nonneg _)

/-- The original site vectors and the five local signals inhabit the
same Gaussian observation space before taking the mask closure. -/
def localFamily (n : ℕ) (c : G.CellIndex) :
    SpatialFamily (volume.restrict (G.chartWindow c))
      ((Fin 5 × ↥(G.sites n)) ⊕ Option (Fin 3 × ↥(G.sites n))) :=
  let F : SpatialFamily (volume.restrict (G.chartWindow c)) (Fin 5 × ↥(G.sites n)) :=
    ⟨fun z => G.chartSiteProfile n c z.1 z.2, fun z => hg.chartSiteProfile_memLp n c z.1 z.2⟩
  F.append (G.restrictedFamily n c)

/-- The closed local observation space used both for exact and for signed
parameters. -/
abbrev localSpace (n : ℕ) (c : G.CellIndex) :=
  (mirrorFamily (M := G.M) 0 c (hg.localFamily n c)).span

def localSite (n : ℕ) (c : G.CellIndex) (j : Fin 5) (z : ↥(G.sites n)) :
    hg.localSpace n c :=
  (mirrorFamily (M := G.M) 0 c (hg.localFamily n c)).vector (none, false, Sum.inl (j, z))

theorem localSite_ae (n : ℕ) (c : G.CellIndex) (j : Fin 5) (z : ↥(G.sites n)) :
    ⇑(hg.localSite n c j z).val =ᵐ[volume.restrict (G.chartWindow c)]
      G.chartSiteProfile n c j z :=
  (mirrorFamily (M := G.M) 0 c (hg.localFamily n c)).vector_ae _

def localSignal (n : ℕ) (c : G.CellIndex) (j : Fin 5) :
    Pattern (G.sites n) → hg.localSpace n c :=
  Signal.linear (hg.localSite n c j) value

def localDensity (n : ℕ) (c : G.CellIndex) (j : Fin 5) : hg.localSpace n c → ℝ :=
  Mixture.density (mass ν (G.sites n)) (hg.localSignal n c j)

theorem localDensity_isDensity (n : ℕ) (c : G.CellIndex) (j : Fin 5) :
    IsDensity (stdGaussian (hg.localSpace n c)) (hg.localDensity n c j) :=
  Mixture.isDensity _ _ (mass_nonneg ν _) (mass_sum ν _)

theorem localSite_congr (n : ℕ) (c : G.CellIndex) {j k : Fin 5}
    (hj : G.chartParameter c j = G.chartParameter c k) :
    hg.localSite n c j = hg.localSite n c k := by
  funext z
  apply Subtype.ext
  apply Lp.ext
  refine (hg.localSite_ae n c j z).trans ?_
  refine Filter.EventuallyEq.trans ?_ (hg.localSite_ae n c k z).symm
  exact Filter.Eventually.of_forall fun x => by simp only [chartSiteProfile, hj]

end ChartBounds
end UniqueCFT.Observation.Spin.AlignedGrid
end
