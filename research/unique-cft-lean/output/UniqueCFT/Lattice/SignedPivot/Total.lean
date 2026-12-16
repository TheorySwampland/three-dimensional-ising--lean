module

public import UniqueCFT.Lattice.SignedPivot.Laplace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Positive exponential readings are total in the local real L² space
of any actual subsequential field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

open Set

variable {U : Set (Point 2)} {f g : RealTest} {w : TemperedField → ℝ}

open scoped ENNReal RealInnerProductSpace

def expField (μ : FieldLaw) (f : RealTest)
    (h : MemLp (fun ω : TemperedField => Real.exp (ω f)) 2 μ.toMeasure) : Lp ℝ 2 μ.toMeasure :=
  h.toLp _

def expVectors (μ : FieldLaw) (U : Set (Point 2)) : Set (Lp ℝ 2 μ.toMeasure) :=
  {v | ∃ f : RealTest, Cone U f ∧ v =ᵐ[μ.toMeasure] fun ω => Real.exp (ω f)}

theorem integral_zero_of_exp (hμ : IsSubsequentialScalingLimit ν p a μ) (ho : IsOpen U)
    {b : Lp ℝ 2 μ.toMeasure} (hb : b ∈ (Submodule.span ℝ (expVectors μ U))ᗮ)
    {s : Set TemperedField} (hs : MeasurableSet[localField U] s) :
    ∫ ω in s, b ω ∂μ.toMeasure = 0 := by
  refine OrderedTest.integral_zero_of_power_pairings hμ (Lp.memLp b)
    (Lp.stronglyMeasurable b).measurable ?_ hs
  have h : Annihilates μ U b := by
    intro f hf
    have hm := memLp_exp hμ hf.1
    let v := expField μ f hm
    have hv : v ∈ expVectors μ U := ⟨f, hf, hm.coeFn_toLp⟩
    have hp := (Submodule.mem_orthogonal _ _).mp hb v (Submodule.subset_span hv)
    rw [← hp, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with ω hω
    change _ = ⟪hm.toLp _ ω, b ω⟫
    simp only [hω, Real.inner_apply, mul_comm]
  exact h.powers hμ (Lp.memLp b) ho

theorem exp_total (hμ : IsSubsequentialScalingLimit ν p a μ) (ho : IsOpen U) :
    lpMeas ℝ ℝ (localField U) 2 μ.toMeasure ≤
      (Submodule.span ℝ (expVectors μ U)).topologicalClosure := by
  intro b hb
  refine Lp.induction_stronglyMeasurable (localField_le U)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun v => v ∈ (Submodule.span ℝ (expVectors μ U)).topologicalClosure) ?_ ?_ ?_ b
    (mem_lpMeas_iff_aestronglyMeasurable.mp hb)
  · intro c s hs hρ
    change indicatorConstLp 2 (localField_le _ _ hs) hρ.ne c ∈
      (Submodule.span ℝ (expVectors μ U)).topologicalClosure
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro g hg
    rw [L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ, integral_zero_of_exp hμ ho hg hs,
      inner_zero_right]
  · intro x y _ _ _ _ _ hx hy
    exact Submodule.add_mem _ hx hy
  exact (Submodule.isClosed_topologicalClosure _).preimage continuous_subtypeVal

end UniqueCFT.SignedPivot
end
