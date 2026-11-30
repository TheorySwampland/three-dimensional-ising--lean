module

public import NonzeroQFT.AngularDensityUniqueness
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.SpecificLimits.Basic

/-! Absolute continuity and densities on configurations of distinct insertions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Filter ConstructiveQFT.OsterwalderSchraderAxiom
open scoped Topology NNReal ENNReal

/-- Open configurations bounded by radius R, with all distinct labels separated
by more than the physical distance δ. -/
def separatedConfigRegion (n R : ℕ) (δ : ℝ) : Set (Config 2 n) :=
  {x | ‖x‖ < (R : ℝ) ∧ ∀ i j, i ≠ j → δ < dist (x i) (x j)}

theorem isOpen_separatedConfigRegion (n R : ℕ) (δ : ℝ) : IsOpen (separatedConfigRegion n R δ) := by
  let P := {p : Fin n × Fin n // p.1 ≠ p.2}
  have h : separatedConfigRegion n R δ = {x : Config 2 n | ‖x‖ < (R : ℝ)} ∩
      ⋂ p : P, {x | δ < dist (x p.val.1) (x p.val.2)} := by
    ext x
    simp only [separatedConfigRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr_right fun _ =>
      ⟨fun h p => h _ _ p.property, fun h i j hij => h ⟨(i,j), hij⟩⟩
  rw [h]
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun p =>
    isOpen_lt continuous_const ((continuous_apply p.val.1).dist (continuous_apply p.val.2)))

theorem separatedConfigRegion_subset_injective {n R : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    separatedConfigRegion n R δ ⊆ {x | Function.Injective x} := by
  intro x hx i j hij
  by_contra hne
  have := hδ.trans_lt (hx.2 i j hne)
  simp [hij] at this

/-- Every distinct configuration occurs in the countable family of bounded
regions with separations tending to zero. -/
theorem injective_iUnion_separatedConfigRegion (n : ℕ) :
    {x : Config 2 n | Function.Injective x} =
      ⋃ k : ℕ, separatedConfigRegion n (k + 1) (1 / (k + 1 : ℝ)) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hsep : ∀ᶠ k : ℕ in atTop, ∀ i j : Fin n, i ≠ j →
        1 / (k + 1 : ℝ) < dist (x i) (x j) := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · exact Eventually.of_forall fun _ hij => (hij h).elim
      · exact (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
          (dist_pos.mpr fun he => h (hx he))).mono fun _ hk _ => hk
    have hbound : ∀ᶠ k : ℕ in atTop, ‖x‖ < (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖x‖)
    obtain ⟨k, hnorm, hk⟩ := (hbound.and hsep).exists
    exact Set.mem_iUnion.mpr ⟨k, by
      refine ⟨?_, hk⟩
      push_cast
      linarith⟩
  · exact Set.iUnion_subset fun k => separatedConfigRegion_subset_injective (by positivity)

/-- Local domination by volume on the bounded separated regions is enough for
absolute continuity off all coincidence diagonals. -/
theorem absolutelyContinuous_injective_of_separated_le {n : ℕ} (ρ : Measure (Config 2 n))
    (h : ∀ (R : ℕ) (δ : ℝ), 0 < δ → ∃ C : ℝ≥0,
      ρ.restrict (separatedConfigRegion n R δ) ≤ (C : ℝ≥0∞) •
        (volume : Measure (Config 2 n)).restrict (separatedConfigRegion n R δ)) :
    ρ.restrict {x | Function.Injective x} ≪ volume := by
  let U (k : ℕ) := separatedConfigRegion n (k + 1) (1 / (k + 1 : ℝ))
  have hU (k) : MeasurableSet (U k) := (isOpen_separatedConfigRegion ..).measurableSet
  intro S hS
  rw [Measure.restrict_apply' (isOpen_setOf_injective_config 2 n).measurableSet,
    injective_iUnion_separatedConfigRegion, Set.inter_iUnion]
  apply measure_iUnion_null
  intro k
  obtain ⟨C, hC⟩ := h (k + 1) (1 / (k + 1 : ℝ)) (by positivity)
  change ρ (S ∩ U k) = 0
  rw [← Measure.restrict_apply' (hU k)]
  exact (Measure.absolutelyContinuous_of_le_smul hC).trans Measure.absolutelyContinuous_restrict hS

/-- Canonical nonnegative real representative of the Radon–Nikodym derivative of
the separated part of a measure on inserted configurations. -/
def separatedJointDensity {n : ℕ} (ρ : Measure (Config 2 n)) (x : Config 2 n) : ℝ :=
  ((ρ.restrict {y | Function.Injective y}).rnDeriv volume x).toReal

theorem measurable_separatedJointDensity {n : ℕ} (ρ : Measure (Config 2 n)) :
    Measurable (separatedJointDensity ρ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem separatedJointDensity_nonneg {n : ℕ} (ρ : Measure (Config 2 n)) (x : Config 2 n) :
    0 ≤ separatedJointDensity ρ x := ENNReal.toReal_nonneg

/-- Every local measure-domination constant is also an essential bound on
the canonical real density throughout that region. -/
theorem ae_separatedJointDensity_le_of_restrict_le {n : ℕ} {ρ : Measure (Config 2 n)}
    {U : Set (Config 2 n)} (hU : MeasurableSet U) (C : ℝ≥0)
    (hC : ρ.restrict U ≤ (C : ℝ≥0∞) • (volume : Measure (Config 2 n)).restrict U) :
    ∀ᵐ x ∂(volume : Measure (Config 2 n)).restrict U, separatedJointDensity ρ x ≤ C := by
  let μ := ρ.restrict {x | Function.Injective x}
  have h : μ.rnDeriv volume ≤ᵐ[(volume : Measure (Config 2 n)).restrict U] fun _ => (C : ℝ≥0∞) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    intro S hS _
    calc
      _ = ∫⁻ x in S ∩ U, μ.rnDeriv volume x :=
        congrArg (fun η : Measure (Config 2 n) => ∫⁻ x, μ.rnDeriv volume x ∂η)
          (Measure.restrict_restrict hS)
      _ ≤ μ (S ∩ U) := Measure.setLIntegral_rnDeriv_le _
      _ ≤ ρ (S ∩ U) := Measure.restrict_le_self _
      _ = ρ.restrict U S := (Measure.restrict_apply' hU).symm
      _ ≤ ((C : ℝ≥0∞) • (volume : Measure (Config 2 n)).restrict U) S := hC S
      _ = _ := by simp [lintegral_const, hS]
  exact h.mono fun x hx => ENNReal.toReal_mono ENNReal.coe_ne_top hx

/-- Integration of a complex joint test supported off coincidences can use the
real separated density against volume. -/
theorem integral_separatedJointDensity {n : ℕ} {ρ : Measure (Config 2 n)} [SigmaFinite ρ]
    (h : ρ.restrict {x | Function.Injective x} ≪ volume)
    (f : Test 2 n) (hi : Integrable (f : Config 2 n → ℂ) ρ)
    (hdis : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n)) :
    Integrable (fun x => (separatedJointDensity ρ x : ℂ) * f x) volume ∧
    (∫ x, f x ∂ρ) = ∫ x, (separatedJointDensity ρ x : ℂ) * f x := by
  let U := {x : Config 2 n | Function.Injective x}
  have hs : Function.support (f : Config 2 n → ℂ) ⊆ U := by
    rw [show U = (coincidenceLocus 2 n)ᶜ from setOf_injective_config_eq_compl_coincidenceLocus 2 n]
    exact (subset_tsupport _).trans (Set.disjoint_left.mp hdis)
  constructor
  · simpa only [separatedJointDensity, ← Complex.real_smul] using
      (integrable_rnDeriv_smul_iff h).mpr hi.integrableOn
  · calc
      _ = ∫ x in U, f x ∂ρ :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.mp hs)).symm
      _ = _ := by simpa only [separatedJointDensity, ← Complex.real_smul] using
        (integral_rnDeriv_smul (f := (f : Config 2 n → ℂ)) h).symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
