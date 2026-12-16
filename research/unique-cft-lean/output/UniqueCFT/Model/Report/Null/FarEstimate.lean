module

public import UniqueCFT.Model.Report.Null.FarExpansion
public import UniqueCFT.Model.Report.Null.FiniteOrder
public import UniqueCFT.Lattice.Report.Null.Resampling.RegularSpan

/-! The physical lattice expansion follows from the real spectral
cutoff and the ideal filtration. The admissible cutoff depends on
the order, not on the chosen insertion or its position. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Weight Space)
open Arc (Mark MeanContinuous)
open Arc.Far
open scoped Classical TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {Δ R : ℝ} {K : Kernel P.menu.A}
    {n : ℕ} {hn : 0 < n} {i : P.menu.I} {w : Weight} {a : P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R) (hr : R < 1/2)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q)
    (L : ∀ e, Arc.Local A P.menu.A →ₗ[A] Mark A ↥(level hcf.1 e))
    (M : ∀ e, Mark A ↥(level hcf.1 e) →ₗ[A] Arc.Local A P.menu.A)
    {ι τ : Type*} {C : ℝ} {U : ℕ} {J : ι → Arc.Local A P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}

include h hq hp

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 900000 in
theorem far_levels
    (hb : ∀ e, B.Small 1 (L e - (radialRead hμ hcf hL hr a e).baseChange A))
    (hl : let _ := localTopology P.menu.A; ∀ e, ScalarRead (A := A)
      (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 e)) (L e))
    (hz : ∀ e X, X ∈ Resampling.extended B w a q → L e X = 0)
    (hlm : ∀ e v, L e (M e v) = v)
    (ho : ∀ e f, e ≠ f → (L e).comp (M f) = 0)
    (g : ι → Sample τ C U)
    (hJ : Framed ((Sample.scale τ C U).pull g) (fun i => (g i).u) (fun i => (g i).width) J)
    (hℓ : MeanContinuous ℓ) (h₀ : ∀ X ∈ Resampling.extended B w a q, ℓ X = 0)
    (l : A →ₗ[ℝ] ℝ) (r : ℝ) :
    ∃ Q : ℕ, ∀ N : ℕ, ∃ D : ℕ, ∀ V : Arc.Local A P.menu.A, (∀ e < r, L e V = 0) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ i, (g i).R ^ N *
        |l (ℓ (Arc.prod A P.menu.A (J i) (shiftA A P.menu.A (g i).u V))) -
          ∑ e ∈ retainedLevels hμ hcf r D,
            l (ℓ (Arc.prod A P.menu.A (J i) (shiftA A P.menu.A (g i).u (M e (L e V)))))| ≤
              K * (g i).H ^ Q := by
  have he := hp
  exact far_expansion hμ hcf g L M hlm ho
    (finite_order hμ hcf h hL hr hq he.compatible L hb hl hz)
    hJ hℓ h₀ he l r

end UniqueCFT.Report.Null
end

