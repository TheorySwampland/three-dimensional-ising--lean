module

public import UniqueCFT.Lattice.Transfer.Remote
public import UniqueCFT.Entropy.Transfer.GermField
import Mathlib.Tactic.Linarith

/-!
# Both half-space descriptions of a plane germ vector

Translate a single vector from a thinner neighborhood into the upper
or lower half-space. Strong continuity is used only after translation.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Metric Entropy.Kosaki Narrow.Germ
open Coupling (planeLift localGerm localField localField_le localField_mono timeTranslate)
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U : Set ℂ} {d t : ℝ} {x : Point 2}

theorem near_time (hx : x ∈ thickening d (planeLift '' U)) : |x 0| < d := by
  obtain ⟨_, ⟨z, _, rfl⟩, he⟩ := mem_thickening_iff.mp hx
  have h := (dist_le_pi_dist x (planeLift z) 0).trans_lt he
  simpa [planeLift, Real.dist_eq] using h

theorem shift_upper (ht : 0 < t) (hs : t < d / 4) :
    timeTranslate t '' thickening t (planeLift '' U) ⊆ upper U d := by
  rintro _ ⟨x, hx, rfl⟩
  have h := abs_lt.mp (near_time hx)
  constructor
  · simp only [timeTranslate, Pi.add_apply, Pi.single_eq_same]
    linarith
  obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := mem_thickening_iff.mp hx
  have hn : dist (timeTranslate t x) x ≤ t := by
    apply (dist_pi_le_iff ht.le).mpr
    intro i
    by_cases hi : i = 0
    · simp [timeTranslate, hi, abs_of_pos ht]
    simpa [timeTranslate, Pi.single_eq_of_ne hi] using ht.le
  exact mem_thickening_iff.mpr ⟨planeLift z, Set.mem_image_of_mem _ hz,
    (dist_triangle _ x _).trans_lt (by linarith)⟩

theorem shift_lower (U : Set ℂ) (t : ℝ) :
    timeTranslate (-t) '' thickening t (planeLift '' U) ⊆ lower := by
  rintro _ ⟨x, hx, rfl⟩
  have h := abs_lt.mp (near_time hx)
  change timeTranslate (-t) x 0 ≤ 0
  simp only [timeTranslate, Pi.add_apply, Pi.single_eq_same]
  linarith

theorem local_sides (hμ : IsSubsequentialScalingLimit ν p a μ) (hd : 0 < d)
    {b : Lp ℝ 2 μ.toMeasure} (hb : b ∈ lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure) :
    b ∈ lpMeas ℝ ℝ (localField (upper U d)) 2 μ.toMeasure ∧
      b ∈ lpMeas ℝ ℝ (localField lower) 2 μ.toMeasure := by
  obtain ⟨f, hf, hlocal⟩ := Coupling.exists_time_translate hμ b
  have hh (t : ℝ) (ht : 0 < t) :
      b ∈ lpMeas ℝ ℝ (localField (thickening t (planeLift '' U))) 2 μ.toMeasure :=
    lpMeas_mono _ ((Coupling.localGerm_le_planeGerm U).trans
      (Coupling.planeGerm_le_localField U ht)) hb
  have hu : Tendsto (fun n => f (Coupling.germWidth n)) atTop (𝓝 b) :=
    hf.comp Coupling.germWidth_tendsto
  have hl : Tendsto (fun n => f (-Coupling.germWidth n)) atTop (𝓝 b) :=
    hf.comp (by simpa only [neg_zero] using Coupling.germWidth_tendsto.neg)
  constructor
  · apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    refine (isClosed_aestronglyMeasurable (localField_le (upper U d))).mem_of_tendsto hu ?_
    filter_upwards [Coupling.germWidth_tendsto.eventually_lt_const
      (show 0 < d / 4 by positivity)] with n hn
    have ht := Coupling.germWidth_pos n
    exact mem_lpMeas_iff_aestronglyMeasurable.mp
      (lpMeas_mono _ (localField_mono (shift_upper ht hn)) (hlocal _ _ (hh _ ht)))
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  refine (isClosed_aestronglyMeasurable (localField_le lower)).mem_of_tendsto hl ?_
  exact Eventually.of_forall fun n => mem_lpMeas_iff_aestronglyMeasurable.mp
    (lpMeas_mono _ (localField_mono (shift_lower U _))
      (hlocal _ _ (hh _ (Coupling.germWidth_pos n))))

theorem Realization.sides (r : Realization ν p a μ) (hd : 0 < d)
    {b : Lp ℝ 2 μ.toMeasure} (hb : b ∈ lpMeas ℝ ℝ (localGerm U) 2 μ.toMeasure) :
    BulkApprox a r.spin (upper U d) (bulkMap μ b) ∧
      BulkApprox a r.spin lower (bulkMap μ b) :=
  ⟨r.bulk_approx (local_sides r.limit hd hb).1, r.bulk_approx (local_sides r.limit hd hb).2⟩

end UniqueCFT.Transfer
end
