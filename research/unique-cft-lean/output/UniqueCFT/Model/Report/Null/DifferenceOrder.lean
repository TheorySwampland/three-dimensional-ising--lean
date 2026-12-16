module

public import UniqueCFT.Model.Report.Null.Difference
public import UniqueCFT.Model.Report.Null.Truncated
public import UniqueCFT.Lattice.Report.Null.DifferenceTest
public import UniqueCFT.Lattice.Report.Null.Lawful

/-! The physical magnetic field supplies the finite-difference
property of the real quotient for every translation. A compatible
lift to a nilpotent algebra preserves this property layer by layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Weight Space)
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {R Δ : ℝ} {K : Kernel P.menu.A}
    {w : Weight} {a : P.menu.A} {u : Space P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]

theorem real_difference (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (hL : Local K R) (hr : R < 1/2)
    (hl : Lawful (table μ hL) (kernel w u) a) (hu : u ∈ P.states w a) (i : Site) :
    realDifference (rapidNull (kernel w u) a) i := by
  apply realDifference_of_resampling a i (Resampling.base w a u)
    (Resampling.base_subtract w a u hu) (Resampling.base_tendsto w a u)
  intro d
  obtain ⟨k,hk⟩ := difference_zero hμ hcf hL hr a i d
  refine ⟨k,fun f j hf => ?_⟩
  obtain ⟨C,hC⟩ := resample_finite hμ hcf hL hr hl _ d (hk f j hf)
  refine ⟨C,fun m x => ?_⟩
  rw [Resampling.base_eval w a u hu]
  exact hC m x

variable {n : ℕ} {hn : 0 < n} {j : P.menu.I}

theorem fixed_difference (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P j μ n hn Δ K)
    (w : Weight) (a : P.menu.A) (i : Site) :
    realDifference (rapidNull (kernel w (encoded P μ K w a)) a) i := by
  obtain ⟨r,_,hr,hL⟩ := h.support
  exact real_difference hμ hcf hL (hr.trans (P.radius_lt j))
    (h.realized.lawful hL w a) (h.realized.encoded_spec w a).mem i

variable {A H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] {B : Base A}
    {D : Mode ℝ ↥(localized P.menu.A) ↥(rapidNull (kernel w (encoded P μ K w a)) a) H}
    {Q : System B (D.scalar A)}

theorem Readout.fixed_difference (q : Readout Q)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P j μ n hn Δ K)
    (hi : D.incl = (rapidNull (kernel w (encoded P μ K w a)) a).subtype)
    (hl : let _ := localTopology P.menu.A; ScalarRead q.L)
    (i : Site) (hS : ∀ x ∈ LinearMap.range Q.σ, shiftA A P.menu.A i x ∈ LinearMap.range Q.σ) :
    ∃ k : ℕ, ∀ f, q.L (((shiftA A P.menu.A i - 1)^k) f) = 0 :=
  q.difference hi (Null.fixed_difference hμ hcf h w a i) hS hl

end UniqueCFT.Report.Null
end
