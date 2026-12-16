module

public import UniqueCFT.Model.Report.Null.MeanResidue
public import UniqueCFT.Model.Report.Null.Compare
public import UniqueCFT.Analysis.Signed.Convergence
import Mathlib.Tactic.Linarith

/-! The residue of the formal stationary functional also agrees
with integration on the magnetic field itself, after averaging all
private letter randomness through the physical readout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped TensorProduct Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {mesh : ℕ → ℝ}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

theorem read_integral (hL : Local K R) (hr : R < 1/2) (a : P.menu.A)
    (f : ↥(localized P.menu.A)) :
    (∫ X, (read hμ hcf hL hr a f).val X ∂μ.toMeasure) = ∫ x, f.val x ∂table μ hL := by
  let G := Lp.const 2 μ.toMeasure (1:ℝ)
  have hg : ∀ᵐ X ∂μ.toMeasure, G X = 1 := Lp.coeFn_const 2 μ.toMeasure (1:ℝ)
  have hG : ∀ᵐ X ∂μ.toMeasure, |G X| ≤ 1 := by
    filter_upwards [hg] with X hX
    rw [hX,abs_one]
  have hm (k : ℕ) (x : Site → P.menu.A) : Projection.mean μ K (box k) x G = 1 := by
    have he : (∫ X, G X * Lift.record K (box k) x X ∂μ.toMeasure) =
        ∫ X, Lift.record K (box k) x X ∂μ.toMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hg] with X hx
      rw [hx,one_mul]
    rw [Projection.mean,he]
    exact div_self (Projection.mass_pos hL μ (box k) x).ne'
  obtain ⟨C,_,hc⟩ := compare_pair hμ hcf hL hr a f zero_lt_one 1
  rw [Signed.integral_vector]
  by_contra h
  have hp := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,hk⟩ := exists_nat_gt (C / |⟪(read hμ hcf hL hr a f).val,G⟫ -
    ∫ x, f.val x ∂table μ hL|)
  have ht := hc k (box k) (Finset.Subset.refl _) G hG
  simp only [hm,mul_one,pow_one] at ht
  have hh := (div_lt_iff₀ hp).mp hk
  exact hh.not_ge ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp.le).trans ht)

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    {φ ψ : P.menu.A → P.menu.A} {ℓ : Arc.Local A P.menu.A →ₗ[A] A}

theorem field_residue (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K) (hL : Local K R) (hr : R < 1/2)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (ht : T.Matches D q) (ho : Odd n) (hv : Arc.Posterior.Solved w a q T)
    (hu : Arc.UniqueStationary (Arc.Posterior.reverse w a q T))
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) φ ψ ℓ)
    (F : Arc.Local A P.menu.A) :
    B.residue (ℓ F) =
      ∫ X, (read hμ hcf hL hr a (coefficient B.residue.toLinearMap F)).val X ∂μ.toMeasure := by
  rw [read_integral]
  exact mean_residue hs hk hf hL hq ht ho hv hu hℓ F

end UniqueCFT.Report.Null
end
