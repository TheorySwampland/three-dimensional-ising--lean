module

public import UniqueCFT.Model.Report.Null.JetFamily
public import UniqueCFT.Lattice.Report.Arc.Far.Expand

/-! Orthogonality uses the distinct physical multipliers and the
common invisible subspace, even though each level may have been
lifted by a different choice of auxiliary maps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level)
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading B n P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    (Q : ∀ d : ℝ, System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A))
    (m : ∀ d, Marker (Q d))
    (hR : ∀ d, (Q d).R = Arc.Posterior.reverse w a q T)
    (he : ∀ d, LinearMap.range (Q d).σ = Resampling.extended B w a q)

open Arc.Far

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 850000

include hR he in
theorem physical_mark_orthogonal :
    ∀ d e, d ≠ e → (m d).L.comp (m e).M = 0 := by
  refine expand_orthogonal (H := fun e => A ⊗[ℝ] ↥(level hcf.1 e)) Q m hR he ?_
  intro d e hne
  refine unit_gap ?_
  rw [realMode_value,realMode_value]
  have ht := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
  exact fun hh => hne (mul_left_cancel₀ (neg_ne_zero.mpr ht.ne') (Real.exp_injective hh))

variable {hμ hcf h hs hk hf hL hr hn} (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

theorem LevelFamily.orthogonal :
    ∀ d e, d ≠ e → (F.marker d).L.comp (F.marker e).M = 0 :=
  physical_mark_orthogonal hμ hcf h hs hk hf hL hr hn F.system F.marker F.reverse F.invisible

theorem LevelFamily.annihilates (d : ℝ) (V : Arc.Local A P.menu.A)
    (hv : V ∈ Resampling.extended B w a q) : (F.marker d).L V = 0 := by
  rw [← F.invisible d] at hv
  exact (F.marker d).toReadout.kill_range hv

end UniqueCFT.Report.Null
end
