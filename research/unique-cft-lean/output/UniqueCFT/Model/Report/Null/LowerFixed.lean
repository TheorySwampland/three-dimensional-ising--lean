module

public import UniqueCFT.Model.Report.Null.LevelFixed
public import UniqueCFT.Model.Report.Null.RealMode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Below energy three the scalar part of the cubically rescaled
transfer differs from one. A projected fixed vector therefore lies
in every layer of the nilpotent filtration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

private theorem lower_unit {A : Type} [CommRing A] [Algebra ℝ A] {n : ℕ} {d : ℝ}
    (hn : 1 < n) (hd : d < 3) :
    IsUnit (1 - (n:A)^3 * algebraMap ℝ A (Real.exp (-Real.log (n:ℝ)*d))) := by
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have he : 1 < (n:ℝ)^3 * Real.exp (-Real.log (n:ℝ)*d) := by
    have hh := Real.log_pos hp
    rw (occs := .pos [1]) [← Real.exp_log (zero_lt_one.trans hp)]
    rw [← Real.exp_natCast_mul,← Real.exp_add,Real.one_lt_exp_iff]
    convert mul_pos hh (sub_pos.mpr hd) using 1
    norm_num
    ring
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he.ne)).map (algebraMap ℝ A)
  simpa only [map_sub,map_one,map_mul,map_pow,map_natCast] using hu

private theorem cancel_mem {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (M : Submodule A V) {y : V} {u : A} (hu : IsUnit (1-u))
    (hy : y - u • y ∈ M) : y ∈ M := by
  have ht : (1-u) • y ∈ M := by
    rw [sub_smul,one_smul]
    exact hy
  have hf := M.smul_mem (↑hu.unit⁻¹ : A) ht
  have he : (↑hu.unit⁻¹ : A) * (1-u) = 1 := hu.unit.inv_mul
  rw [smul_smul,he,one_smul] at hf
  exact hf

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ d : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A)}
    (m : Marker Q)

theorem lower_fixed_zero (hd : d < 3) (y : A ⊗[ℝ] ↥(level hcf.1 d))
    (hy₀ : levelInclude hμ hcf A d (levelProject hμ hcf A d y) = y)
    (hy : levelProject hμ hcf A d y = (n:A)^3 • levelProject hμ hcf A d (m.C y)) :
    y = 0 := by
  let c := algebraMap ℝ A (Real.exp (-Real.log (n:ℝ)*d))
  have hu : IsUnit (1 - (n:A)^3 * c) := lower_unit hn hd
  have hv (k : ℕ) : y ∈ B.layer _ k := by
    induction k with
    | zero => rw [Base.layer_zero]; exact Submodule.mem_top
    | succ k ih =>
      have hp := B.push (levelProject hμ hcf A d) (m.Cbase.push ih)
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul] at hp
      have hz := (B.layer _ _).smul_mem ((n:A)^3) hp
      change (n:A)^3 • (levelProject hμ hcf A d (m.C y) -
        c • levelProject hμ hcf A d y) ∈ _ at hz
      rw [smul_sub,← hy,smul_smul] at hz
      have hq := B.push (levelInclude hμ hcf A d) hz
      rw [map_sub,map_smul,hy₀] at hq
      exact cancel_mem _ hu hq
  simpa only [Base.layer_order,Submodule.mem_bot] using hv B.order

end UniqueCFT.Report.Null
end
