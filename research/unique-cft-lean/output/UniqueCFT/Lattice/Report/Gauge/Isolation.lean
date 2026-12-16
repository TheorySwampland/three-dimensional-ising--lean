module

public import UniqueCFT.Lattice.Report.Observed
public import UniqueCFT.Lattice.Report.Annulus
public import UniqueCFT.Lattice.Report.Seam.Cell
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith

/-! A reading in the fixed inner cube of a cell against an arbitrary
nonnegative likelihood on finitely many exterior spins. The comparison
is uniform in the cell center and the exterior support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open Filter MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern readPattern)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {r R C : ℝ} {S T : Finset Site} {F G : SpinConfiguration → ℝ}
  {D : ℕ} {z : Site}

theorem integral_le_of_kernel (ν : CriticalState)
    (h : ∀ x, |kernel ν S T x| ≤ C)
    (hf : SpinLocal S F) (hg : SpinLocal T G) (hp : ∀ σ, 0 ≤ F σ) (hq : ∀ σ, 0 ≤ G σ) :
    (∫ σ, F σ * G σ ∂ν.val.toMeasure) ≤
      C * (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, G σ ∂ν.val.toMeasure) := by
  let f := fun x : Pattern S => F (extendSpin S x)
  let g := fun y : Pattern T => G (extendSpin T y)
  have he (σ : SpinConfiguration) : f (readPattern S σ) = F σ := hf.factor σ
  have hk (σ : SpinConfiguration) : g (readPattern T σ) = G σ := hg.factor σ
  have hm := weighted_micro_mean ν S T (fun p => f p.1 * g p.2)
  have hi := micro_mean ν S f
  have hj := micro_mean ν T g
  simp only [he,hk] at hm hi hj
  rw [← hm,← hi,← hj,mul_assoc,← Law.pair_factor,← Law.mean_const_mul]
  apply Law.mean_mono
  intro p
  rw [mul_comm _ (kernel _ _ _ _)]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h p)) (mul_nonneg (hp _) (hq _))

theorem cell_clearance (hD : 0 < D) (hp : 0 < R) (hu : R < 1/2)
    (ht : Disjoint T (Seam.cell D z)) {j : Site} (hj : j ∈ T) :
    Annulus.radius R (D : ℝ)⁻¹ ≤ latticeRadius (j - D • z) := by
  have ha : 0 < (D : ℝ)⁻¹ := by positivity
  have hd : (D : ℝ)⁻¹ * D = 1 := inv_mul_cancel₀ (by positivity)
  apply le_of_not_ge
  intro hk
  exact Finset.disjoint_left.mp ht hj (Seam.core_subset_cell ha hd hp hu z
    (mem_translate.mpr (Annulus.mem_core.mpr hk)))

theorem exists_kernel_clearance (ν : CriticalState) (hr : 0 < r) (hR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ (z : Site) (T : Finset Site),
      (∀ j ∈ T, Annulus.radius R (D : ℝ)⁻¹ ≤ latticeRadius (j - D • z)) →
      ∀ x, |kernel ν (translate (D • z) (Annulus.core r (D : ℝ)⁻¹)) T x| ≤ C := by
  let d := (R-r)/10
  have hd : 0 < d := by unfold d; linarith only [hR]
  obtain ⟨k,hk,hk'⟩ := Annulus.exists_ratio hr hd
  obtain ⟨b,C,_,hC,hh⟩ := exists_kernel_bound ν k hk
  have hlim : Tendsto (fun D : ℕ => (D : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,hlim.eventually hk',
    ((Annulus.radius_diverges hd).comp hlim).eventually (eventually_ge_atTop b),
    hlim.eventually (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds hd))]
    with D hD hratio hbig hsmall z T ht
  have ha : 0 < (D : ℝ)⁻¹ := by positivity
  have hw := Annulus.radius_room ha hr hd (R := R) (by unfold d; linarith only [hR]) hsmall
  refine hh (D • z) (Annulus.radius d (D : ℝ)⁻¹) hbig _ _ ?_ ?_
  · exact fun _ hi => (Annulus.mem_core.mp (mem_translate.mp hi)).trans hratio
  intro i hi j hj
  have hi' := Annulus.mem_core.mp (mem_translate.mp hi)
  have hj' := ht j hj
  have he := IsingI.Harnack.radius_triangle j i (D • z)
  omega

theorem exists_isolation (ν : CriticalState) (hr : 0 < r) (hu : r < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ (z : Site) (T : Finset Site)
      (F G : SpinConfiguration → ℝ),
      SpinLocal (translate (D • z) (Annulus.core r (D : ℝ)⁻¹)) F →
      SpinLocal T G → Disjoint T (Seam.cell D z) → (∀ σ, 0 ≤ F σ) → (∀ σ, 0 ≤ G σ) →
      (∫ σ, F σ * G σ ∂ν.val.toMeasure) ≤
        C * (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, G σ ∂ν.val.toMeasure) := by
  obtain ⟨R,hR,hR'⟩ := exists_between hu
  obtain ⟨C,hC,hk⟩ := exists_kernel_clearance ν hr hR
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,hk] with D hD hd z T F G hf hg ht hp hq
  exact integral_le_of_kernel ν (hd z T (fun _ hj =>
    cell_clearance hD (hr.trans hR) hR' ht hj)) hf hg hp hq

end UniqueCFT.Report.Gauge
end
