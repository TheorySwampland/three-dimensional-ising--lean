module

public import UniqueCFT.Model.Report.Null.PosteriorMarker
public import UniqueCFT.Model.Report.Projection.PredictGauge
public import UniqueCFT.Lattice.Report.Null.RapidMap
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Continuity of the physical reduced inverse in the rapidly
localized topology. The centered posterior thus supplies a normalized
continuous marking on every spherical level. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

local instance (priority := high) physicalMarkTopology (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]

variable [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n) (d : ℝ)
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : ∀ l : A →ₗ[ℝ] ℝ, coefficient l q ∈
      (Submodule.span ℝ (P.states w a)).topologicalClosure)
    (ht : T.Matches D q) (ho : Odd n)
    (hu : Arc.Posterior.CenterLaw w a q q T)

open _root_.UniqueCFT.Radial (predict predict_gauge controlled_inverse)

theorem realMode_inverse_continuous :
    Continuous (realMode hμ hcf h hs hk hf hL hr hn d).G := by
  let ht' := Real.log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
  let V := (controlled_inverse hμ hcf d ht').choose
  change Continuous ((predict hL h.realized).comp (V.comp (layers μ hL hr a)))
  obtain ⟨M,hM,hm⟩ := (controlled_inverse hμ hcf d ht').choose_spec.2
  apply continuous_of_gauge
  intro k
  obtain ⟨C,_,hc⟩ := predict_gauge hL h.realized k
  have hsum : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
  refine ⟨k+2, C * (M * 2^(k+2)) * (∑' j : ℕ, 1 / ((j:ℝ)+1)^2),fun f => ?_⟩
  let b := fun j : ℕ => M * ((2^(k+2) * gauge (k+2) f) / ((j:ℝ)+1)^(k+2))
  let F := V (layers μ hL hr a f)
  have hb (j) : ∀ᵐ ω ∂μ.toMeasure, |F.val j ω| ≤ b j := by
    have hx := slice_gauge a f (k+2) j
    exact hm _ _ _ (readField_norm μ hL a (box j) hx) (readField_bound μ hL a (box j) hx)
  have he : (fun j : ℕ => (1+(j:ℝ))^k * b j) =
      fun j : ℕ => (M * 2^(k+2)) * (1 / ((j:ℝ)+1)^2) * gauge (k+2) f := by
    funext j
    unfold b
    rw [add_comm (1:ℝ) (j:ℝ),pow_add ((j:ℝ)+1)]
    field_simp
  have hl : Summable (fun j : ℕ => (1+(j:ℝ))^k * b j) := by
    rw [he]
    exact (hsum.mul_left _).mul_right _
  refine (hc F b hb hl).trans_eq ?_
  rw [he,tsum_mul_right,tsum_mul_left]
  ring

include hq hp ht ho hu

theorem posterior_marker :
    ∃ Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A),
      Q.R = Arc.Posterior.reverse w a q T ∧
      LinearMap.range Q.σ = Resampling.extended B w a q ∧
      ∃ m : Marker Q, ScalarRead m.L ∧
        ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).U y) = y := by
  exact posterior_marker_of_continuous hμ hcf h hs hk hf hL hr hn d hq hp ht ho hu
    (realMode_inverse_continuous hμ hcf h hs hk hf hL hr hn d)

end UniqueCFT.Report.Null
end
