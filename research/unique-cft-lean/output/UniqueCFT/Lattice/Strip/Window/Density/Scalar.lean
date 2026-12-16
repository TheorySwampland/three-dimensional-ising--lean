module

public import UniqueCFT.Lattice.Strip.Window.Density.Likelihood
public import UniqueCFT.Lattice.Strip.Window.GermReadBounded
import Mathlib.Tactic.Positivity

/-! Bounded scalar measurements on the common magnetic coupling. Their
limits see the actual plane field only. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood Coupling

namespace Density

set_option synthInstance.maxSize 512

variable {μ : FieldLaw} {F G : ℕ → Coupling.Space → ℝ}

/-- A uniformly bounded measurement whose limit is a function on the
physical time-zero plane. A finite initial segment can be discarded. -/
structure Scalar (μ : FieldLaw) (F : ℕ → Coupling.Space → ℝ) where
  value : TemperedField → ℝ
  meas : ∀ n, Measurable (F n)
  visible : Measurable[globalGerm] value
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ ω, |F n ω| ≤ K
  bounded : ∃ K : ℝ, ∀ᵐ ω ∂μ.toMeasure, |value ω| ≤ K
  limit : TendstoInMeasure (law μ) F atTop (value ∘ Prod.fst)

namespace Scalar

def mul (f : Scalar μ F) (g : Scalar μ G) :
    Scalar μ (fun n ω => F n ω * G n ω) where
  value z := f.value z * g.value z
  meas n := (f.meas n).mul (g.meas n)
  visible := f.visible.mul g.visible
  bound := by
    obtain ⟨K, hk, hu⟩ := f.bound
    obtain ⟨L, hl, hv⟩ := g.bound
    refine ⟨K * L, mul_nonneg hk hl, ?_⟩
    filter_upwards [hu, hv] with n hn hn'
    intro z
    rw [abs_mul]
    exact mul_le_mul (hn z) (hn' z) (abs_nonneg _) hk
  bounded := by
    obtain ⟨K, hu⟩ := f.bounded
    obtain ⟨L, hv⟩ := g.bounded
    refine ⟨K * L, ?_⟩
    filter_upwards [hu, hv] with z hz hz'
    rw [abs_mul]
    exact mul_le_mul hz hz' (abs_nonneg _) ((abs_nonneg _).trans hz)
  limit := binary_in_measure (· * ·) f.limit g.limit
    (fun n => ((f.meas n).mul (g.meas n)).aestronglyMeasurable)
    (.of_forall fun _ _ _ hu hv => hu.mul hv)

def sqrt (f : Scalar μ F) : Scalar μ (fun n z => Real.sqrt (F n z)) where
  value z := Real.sqrt (f.value z)
  meas n := (f.meas n).sqrt
  visible := f.visible.sqrt
  bound := by
    obtain ⟨K, _, hu⟩ := f.bound
    refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
    filter_upwards [hu] with n hn
    intro z
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hn z))
  bounded := by
    obtain ⟨K, hu⟩ := f.bounded
    refine ⟨Real.sqrt K, ?_⟩
    filter_upwards [hu] with z hz
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans hz)
  limit := binary_in_measure (fun u _ => Real.sqrt u) f.limit f.limit
    (fun n => (f.meas n).sqrt.aestronglyMeasurable)
    (.of_forall fun _ _ _ hu _ => hu.sqrt)

def of_eq (f : Scalar μ F) (h : F = G) : Scalar μ G := h ▸ f

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {r : UniqueCFT.Transfer.Realization ν p a μ} {S E T : ℕ → Finset PlaneSite}
    (q : FieldRatio (planeLaw ν) (law μ) globalGerm Prod.fst (sample r) S E T)

def of_ratio :
    Scalar μ (fun n z => ratio (planeLaw ν) (S n) (E n) (T n) (sample r n z)) where
  value := q.value
  meas n := (measurable_ratio _ _ _ _).comp (sample_law r n).measurable
  visible := q.measurable
  bound := by
    refine ⟨q.C, zero_le_one.trans q.one, ?_⟩
    filter_upwards [q.bound] with n hn
    intro z
    rw [abs_of_pos (ratio_pos (positive_planeLaw ν) _ _ _ _)]
    exact (hn _ _).2
  bounded := ⟨q.C, .of_forall fun z => by rw [abs_of_pos (q.pos z)]; exact q.upper z⟩
  limit := q.tendsto

def root :
    Scalar μ (fun n z => Real.sqrt ((ratio (planeLaw ν) (S n) (E n) (T n) (sample r n z))⁻¹)) where
  value := q.root
  meas n := ((measurable_ratio _ _ _ _).comp (sample_law r n).measurable).inv.sqrt
  visible := q.root_measurable
  bound := by
    refine ⟨Real.sqrt q.C, Real.sqrt_nonneg _, ?_⟩
    filter_upwards [q.bound] with n hn
    intro z
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [inv_le_iff_one_le_mul₀ (ratio_pos (positive_planeLaw ν) _ _ _ _)]
    exact (hn _ _).1
  bounded := ⟨_, .of_forall q.root_bound⟩
  limit := binary_in_measure (fun u _ => Real.sqrt u)
    (q.inverse_limit fun n => (sample_law r n).measurable) q.tendsto
    (fun n => (((measurable_ratio _ _ _ _).comp
      (sample_law r n).measurable).inv.sqrt).aestronglyMeasurable)
    (.of_forall fun _ _ _ hu _ => hu.sqrt)

end Scalar

end Density


end UniqueCFT.StripWindow
end
