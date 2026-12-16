module

public import UniqueCFT.Model.Report.Null.Read
public import UniqueCFT.Lattice.Report.Null.Coordinate
public import UniqueCFT.Conformal.Radial.SeriesInverse
public import UniqueCFT.Conformal.Radial.SeriesUnit

/-! The real base of the invisible quotient. Given a table predictor
preserving the measured coordinates and a coarse transfer of those
coordinates, the actual sphere supplies the section and both reduced
inverse identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (boundedSeries sumSeries level controlled_inverse
  representative representative_self representative_other)
open Real (exp)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R Δ t : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

def radialRead {A : Type} [Fintype A] {K : Kernel A}
    (hL : Local K R) (hr : R < 1/2) (a : A) (d : ℝ) :
    ↥(localized A) →ₗ[ℝ] level hcf.1 d :=
  (_root_.UniqueCFT.Radial.reading hcf.1 d).comp (read hμ hcf hL hr a)

def rapidNull {A : Type} [Fintype A] [TopologicalSpace A]
    (Q : Site → (Site → A) → Law A) (a : A) : Submodule ℝ ↥(localized A) :=
  (invisible Q a).comap (localized A).subtype

variable {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n} {K : Kernel P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {Q : Site → (Site → P.menu.A) → Law P.menu.A} {a : P.menu.A}
    (h : Fixed P i μ n hn Δ K) (hL : Local K R) (hr : R < 1/2)
    (hl : Lawful (table μ hL) Q a)
    (predictor : boundedSeries μ →ₗ[ℝ] ↥(localized P.menu.A))
    (hp : ∀ e f, radialRead hμ hcf hL hr a e (predictor f) =
      _root_.UniqueCFT.Radial.reading hcf.1 e (sumSeries hμ hcf f))
    (coarse : Module.End ℝ ↥(localized P.menu.A))
    (ht : 0 < t) (hc : ∀ e f, radialRead hμ hcf hL hr a e (coarse f) =
      exp (-t*e) • radialRead hμ hcf hL hr a e f)

def radialMode (d : ℝ) :
    Mode ℝ ↥(localized P.menu.A) ↥(rapidNull Q a) ↥(level hcf.1 d) :=
  Mode.of_coordinates (rapidNull Q a) d (H := fun e => ↥(level hcf.1 e))
    (radialRead hμ hcf hL hr a) coarse
    (predictor.comp ((controlled_inverse hμ hcf d ht).choose.comp (layers μ hL hr a)))
    (predictor.comp (representative hμ hcf d))
    (fun e => exp (-t*e)) (fun _ _ he =>
      mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') (Real.exp_injective he))
    (coordinates_iff hμ hcf h hL hr hl) hc
    (fun e f => by
      rw [LinearMap.comp_apply,hp,LinearMap.comp_apply]
      exact (controlled_inverse hμ hcf d ht).choose_spec.1 e _)
    (fun w => by
      rw [LinearMap.comp_apply,hp]
      exact representative_self hμ hcf w)
    (fun _ he w => by
      rw [LinearMap.comp_apply,hp]
      exact representative_other hμ hcf he w)

end UniqueCFT.Report.Null
end
