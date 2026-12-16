module

public import UniqueCFT.Model.Report.Null.VacuumEstimate
public import UniqueCFT.Conformal.Radial.Vacuum
import Mathlib.Tactic.Linarith

/-! The full energy-zero space consists of constants. Consequently
a centred insertion, regardless of spin parity, has no nonpositive
coordinate in the deformed marker family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level finite_level)
open Arc.Far
open scoped Classical Topology TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {V : Arc.Local A P.menu.A}
    {T : Arc.Reading B n P.menu.A}

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

open _root_.UniqueCFT.Radial (mem_level_iff spinLp_ae neg_preserving)

theorem zero_level_spin (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hcf : IsConformalField μ Δ) (x : level hcf.1 0) :
    levelSpin hμ hcf 0 x = x := by
  have hc := ((mem_level_iff hμ hcf).mp x.property).constant hμ
  apply Subtype.ext
  apply Subtype.ext
  apply Lp.ext
  refine (spinLp_ae hμ _).trans ?_
  filter_upwards [hc,(neg_preserving hμ).quasiMeasurePreserving.ae hc] with X hX hX'
  exact hX'.trans hX.symm

variable (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)

include F hℓ

theorem LevelFamily.nonpositive (hV : ℓ V = 0) (e : ℝ) (he : e ≤ 0) :
    (F.marker e).L V = 0 := by
  rcases he.eq_or_lt with rfl|ht
  · refine (F.marker 0).centered_zero (F.normalized 0) ?_ ℓ ?_ ?_ (Arc.one _)
      hℓ.unit hV (fun l => ?_)
    · rw [realMode_value,mul_zero,Real.exp_zero]
    · rw [F.reverse]
      exact hℓ.invariant
    · intro y
      exact hℓ.kill _ (by rw [←F.invisible]; exact LinearMap.mem_range_self _ _)
    rw [realMode_section]
    exact section_zero_even hμ hcf hL h.realized _ (zero_level_spin hμ hcf _)
  exact coefficient_ext (A := A) (S := ↥(level hcf.1 e)) ((F.marker e).L V)
    (fun _ => negative_level hμ hcf ht _)

theorem LevelFamily.zero_mean (hV : (F.marker 0).L V = 0) : ℓ V = 0 := by
  have hd : ((realMode hμ hcf h hs hk hf hL hr hn 0).scalar A).value = 1 := by
    change algebraMap ℝ A (realMode hμ hcf h hs hk hf hL hr hn 0).value = 1
    rw [realMode_value,mul_zero,Real.exp_zero,map_one]
  have hr' : ∀ X, ℓ ((F.system 0).R X) = ℓ X := by rw [F.reverse]; exact hℓ.invariant
  have hz : ∀ y, ℓ ((F.system 0).σ y) = 0 :=
    fun y => hℓ.kill _ (by rw [←F.invisible]; exact LinearMap.mem_range_self _ _)
  rw [(F.marker 0).stationary_section (F.normalized 0) hd ℓ hr' hz,hV,map_zero,map_zero]

end UniqueCFT.Report.Null
end
