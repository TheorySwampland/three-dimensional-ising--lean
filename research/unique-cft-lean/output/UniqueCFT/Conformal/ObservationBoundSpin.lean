module

public import UniqueCFT.Conformal.ObservationBoundMixture
public import UniqueCFT.Observation.Signal
import NonzeroQFT.FreeObservable
import NonzeroQFT.Magnetization
import NonzeroQFT.SelectionSupport

/-! Actual spin patterns and their projections. Compactly supported lattice
tests see finitely many sites on every positive mesh. The site weights below
use exactly the test normalization of the given lattice field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (integral_spinCylinderObservable exists_box_of_hasCompactSupport
    isMagnetizationAtMesh rawMagnetization_apply_eq_tsum)
open scoped Topology RealInnerProductSpace

/-- Finite spin patterns on an arbitrary set of lattice sites. -/
abbrev Pattern (S : Finset Site) := ↥S → Bool

/-- The actual marginal of the infinite-volume critical state. -/
def mass (ν : CriticalState) (S : Finset Site) (ρ : Pattern S) : ℝ :=
  ν.val.toMeasure.real {σ | ∀ x : ↥S, σ x.val = ρ x}

theorem mass_nonneg (ν : CriticalState) (S : Finset Site) (ρ : Pattern S) :
    0 ≤ mass ν S ρ := ENNReal.toReal_nonneg

theorem mass_sum (ν : CriticalState) (S : Finset Site) :
    ∑ ρ, mass ν S ρ = 1 := by
  simpa [mass] using (integral_spinCylinderObservable ν S (fun _ => 1)).symm

/-- At fixed support the marginal is obtained from finite free boxes. -/
theorem tendsto_box_mass (ν : CriticalState) (S : Finset Site) (ρ : Pattern S) :
    Tendsto (fun r => boxCylinderProbability criticalBeta r S ρ) atTop (𝓝 (mass ν S ρ)) :=
  ν.property S ρ

/-- Read a single spin on a finite pattern. -/
def value {S : Finset Site} (x : ↥S) (ρ : Pattern S) : ℝ := if ρ x then 1 else -1

theorem value_sq {S : Finset Site} (x : ↥S) (ρ : Pattern S) : value x ρ ^ 2 = 1 := by
  unfold value
  split <;> norm_num

/-- Site coefficient of the normalized magnetization, including the
cell volume. -/
def coefficient (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (f : RealTest) (x : Site) : ℝ :=
  (normalization ν p a)⁻¹ * a ^ 3 * f (latticePoint a x)

/-- Project a spin pattern onto arbitrary site coefficients. -/
def project {S : Finset Site} (u : ↥S → ℝ) (ρ : Pattern S) : ℝ :=
  ∑ x, value x ρ * u x

/-- The test can have either sign and need not coincide with the reference
probe used for the normalization. -/
def Captures (S : Finset Site) (a : ℝ) (f : RealTest) : Prop :=
  ∀ x : Site, x ∉ S → f (latticePoint a x) = 0

variable {S : Finset Site} {a : ℝ} {f g : RealTest}

theorem exists_captures_pair (ha : 0 < a)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ)) :
    ∃ S : Finset Site, Captures S a f ∧ Captures S a g := by
  obtain ⟨R, hR⟩ := exists_box_of_hasCompactSupport ha hf
  obtain ⟨T, hT⟩ := exists_box_of_hasCompactSupport ha hg
  exact ⟨box R ∪ box T, fun x hx => hR x (fun h => hx (Finset.mem_union_left _ h)),
    fun x hx => hT x (fun h => hx (Finset.mem_union_right _ h))⟩

theorem Captures.normalized_eq (hf : Captures S a f) (ha : 0 < a)
    (ν : CriticalState) (p : NormalizationTest) (σ : SpinConfiguration) :
    normalizedMagnetization ν p a σ f =
      project (fun x : ↥S => coefficient ν p a f x.val) (fun x => σ x.val) := by
  change (normalization ν p a)⁻¹ * rawMagnetization a σ f = _
  have hraw : rawMagnetization a σ f =
      ∑' x, (a ^ 3 * spinValue σ x) * f (latticePoint a x) :=
    rawMagnetization_apply_eq_tsum ha σ f
  rw [hraw, tsum_eq_sum (s := S)
    (fun x hx => by rw [hf x hx, mul_zero]), Finset.mul_sum, ← Finset.sum_attach, project]
  exact Finset.sum_congr rfl fun x _ => by unfold value spinValue coefficient; ring

theorem Captures.cosine_eq (hf : Captures S a f) (ha : 0 < a)
    (ν : CriticalState) (p : NormalizationTest) :
    fieldCosine (normalizedFieldLaw ν p a) f =
      ∑ ρ : Pattern S, mass ν S ρ *
        Real.cos (project (fun x : ↥S => coefficient ν p a f x.val) ρ) := by
  have hm : Measurable (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  have hc : Continuous (fun ω : TemperedField => Real.cos (ω f)) :=
    Real.continuous_cos.comp (continuous_eval_const f)
  rw [fieldCosine_eq_integral, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hc.measurable.aestronglyMeasurable]
  simp_rw [hf.normalized_eq ha ν p]
  exact integral_spinCylinderObservable ν S
    (fun ρ => Real.cos (project (fun x : ↥S => coefficient ν p a f x.val) ρ))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Linear reports read only the scalar product of the test vector with
each site's signal vector. No orthogonality hypothesis is needed here. -/
theorem inner_signal (u : ↥S → E) (v : E) (ρ : Pattern S) :
    ⟪v, Signal.linear u value ρ⟫ = project (fun x => ⟪u x, v⟫) ρ := by
  rw [real_inner_comm, Signal.inner_linear]
  rfl

/-- Exact agreement of coefficients identifies the finite mixture
projection with the normalized lattice field at this mesh. -/
theorem Captures.projectedCosine_eq (hf : Captures S a f) (ha : 0 < a)
    (ν : CriticalState) (p : NormalizationTest) (u : ↥S → E) (v : E)
    (hu : ∀ x : ↥S, ⟪u x, v⟫ = coefficient ν p a f x.val) :
    Mixture.projectedCosine (mass ν S) (Signal.linear u value) v =
      fieldCosine (normalizedFieldLaw ν p a) f := by
  rw [hf.cosine_eq ha ν p]
  simp only [Mixture.projectedCosine, inner_signal, hu]

end UniqueCFT.Observation.Spin
end
