module

public import UniqueCFT.Lattice.Report.Lift.SiteValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Field

/-! A finite table has a product likelihood. On each open interval
where the perturbation is permitted, its derivative is bounded by the
number of sites times the direction bound, before any integration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {K : Kernel P.menu.A} (μ : FieldLaw) (hk : Local K (P.menu.radius i))
    (L : Direction P i) (S : Finset Site) (x : Site → P.menu.A)

private def entry (K : Kernel P.menu.A) (L : Direction P i) (S : Finset Site)
    (x : Site → P.menu.A) (j : Site) (X : TemperedField) : ℝ :=
  L.val (x j) (Coupling.shift (latticePoint 1 j) X) * record K (S.erase j) x X

private theorem entry_bound {C : ℝ} (hC : ∀ y X, |L.val y X| ≤ C)
    (j : Site) (X : TemperedField) : ‖entry K L S x j X‖ ≤ C := by
  rw [Real.norm_eq_abs,entry,abs_mul,abs_of_pos (Projection.positive K _ x X)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Projection.record_le K _ x X)).trans (hC _ _)

include hk in
private theorem entry_integrable (j : Site) : Integrable (entry K L S x j) μ.toMeasure := by
  obtain ⟨C,hC⟩ := L.bounded
  have hf := ((L.measurable (x j)).comp
    (Coupling.shift (latticePoint 1 j)).continuous.measurable).aestronglyMeasurable
      (μ := μ.toMeasure)
  refine (integrable_const C).mono' (hf.mul (Projection.bounded_record hk μ _ x).measurable) ?_
  exact .of_forall (entry_bound L S x hC j)

private theorem entry_deriv {z₀ : ℝ} (hz : ∀ᶠ z in 𝓝 z₀, Permitted K L z)
    (X : TemperedField) :
    HasDerivAt (fun z => record (perturb K L z) S x X)
      (∑ j ∈ S, entry (perturb K L z₀) L S x j X) z₀ := by
  let Y (j : Site) := Coupling.shift (latticePoint 1 j) X
  have ha (j : Site) : HasDerivAt (fun z => (perturb K L z (Y j)).mass (x j))
      (L.val (x j) (Y j)) z₀ := by
    have hh := ((hasDerivAt_id' z₀).mul_const (L.val (x j) (Y j))).const_add
      ((K (Y j)).mass (x j))
    rw [one_mul] at hh
    exact hh.congr_of_eventuallyEq (hz.mono fun _ h => h.mass _ _)
  have he := HasDerivAt.fun_finsetProd (u := S) (fun j _ => ha j)
  simpa only [entry,record,Y,smul_eq_mul,mul_comm (L.val _ _)] using he

include hk

theorem mass_deriv {z₀ : ℝ} (hz : ∀ᶠ z in 𝓝 z₀, Permitted K L z) :
    HasDerivAt (fun z => Projection.mass μ (perturb K L z) S x)
      (∑ j ∈ S, ∫ X, L.val (x j) (Coupling.shift (latticePoint 1 j) X) *
        record (perturb K L z₀) (S.erase j) x X ∂μ.toMeasure) z₀ := by
  obtain ⟨C,hC⟩ := L.bounded
  let F (z : ℝ) := record (perturb K L z) S x
  let G (z : ℝ) (X : TemperedField) := ∑ j ∈ S, entry (perturb K L z) L S x j X
  have hu (z : ℝ) := Projection.bounded_record (hk.perturb L z) μ S x
  have he (j : Site) := entry_integrable μ (hk.perturb L z₀) L S x j
  have hi : Integrable (G z₀) μ.toMeasure := integrable_finsetSum S (fun j _ => he j)
  have hs : {z : ℝ | ∀ᶠ t in 𝓝 z, Permitted K L t} ∈ 𝓝 z₀ :=
    eventually_eventually_nhds.mpr hz
  have hb (X : TemperedField) (z : ℝ) : ‖G z X‖ ≤ ∑ _j ∈ S, C :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => entry_bound L S x hC j X)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hs
    (.of_forall fun z => (hu z).measurable) ((hu z₀).integrable le_rfl)
    hi.aestronglyMeasurable (.of_forall fun X z _ => hb X z) (integrable_const _)
    (.of_forall fun X _ h => entry_deriv L S x h X)).2
  unfold G at hd
  rw [integral_finsetSum S (fun j _ => he j)] at hd
  exact hd

theorem log_mass_deriv {z₀ : ℝ} (hz : ∀ᶠ z in 𝓝 z₀, Permitted K L z) :
    HasDerivAt (fun z => Real.log (Projection.mass μ (perturb K L z) S x))
      (∑ j ∈ S, siteValue μ (perturb K L z₀) L S x j) z₀ := by
  have hd := (mass_deriv μ hk L S x hz).log
    (Projection.mass_pos (hk.perturb L z₀) μ S x).ne'
  rw [Finset.sum_div] at hd
  exact hd

end UniqueCFT.Report.Lift
end
