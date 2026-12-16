module

public import UniqueCFT.Model.Report.Null.LevelFixed
public import UniqueCFT.Model.Report.Null.RealMode
public import UniqueCFT.Lattice.Report.Null.MarkerResidue
public import UniqueCFT.Lattice.Report.Null.Normalize
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring

/-! Energy-three markers restricted to the even cubic sector. Their
residue is the physical posterior section with multiplier n⁻³. After
normalization the transfer differs from the identity by an operator
whose power at the order of the augmentation ideal vanishes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.PairMarker

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level symmetricLevel symmetricProjection symmetricProjection_self)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private theorem normalized_power {A V : Type} [CommRing A] [Algebra ℝ A]
    [AddCommGroup V] [Module A V] (b : Base A) {Z : Module.End A V} (h : b.Small 1 Z) :
    Z^b.order = 0 := by
  have hu (k : ℕ) : b.Small k (Z^k) := by
    induction k with
    | zero =>
      intro x
      rw [Base.layer_zero]
      exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ']
      exact h.comp ih
  exact (hu b.order).order_eq_zero

private theorem unscale {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    (a : A) (Z : Module.End A V) (h : IsUnit (a • Z)) : IsUnit Z := by
  let U : Module.End A V := ↑h.unit⁻¹
  have h₁ : (a • Z) * U = 1 := h.unit.mul_inv
  have h₂ : U * (a • Z) = 1 := h.unit.inv_mul
  refine ⟨⟨Z,a • U,?_,?_⟩,rfl⟩
  · rw [mul_smul_comm,← smul_mul_assoc]
    exact h₁
  · rw [smul_mul_assoc,← mul_smul_comm]
    exact h₂

private theorem scale_unit {A V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup V]
    [Module A V] (b : Base A) (a : A) (Z : Module.End A V) (h : b.Small 1 (a • Z - 1)) :
    IsUnit Z := by
  apply unscale a
  simpa only [sub_add_cancel] using h.nilpotent.isUnit_add_one

private theorem scale_cancel {A : Type} [CommRing A] [Algebra ℝ A] {n : ℕ} (hn : 1 < n) :
    (n:A)^3 * algebraMap ℝ A (Real.exp (-Real.log (n:ℝ)*3)) = 1 := by
  have he : (n:ℝ)^3 * Real.exp (-Real.log (n:ℝ)*3) = 1 := by
    have hh : 0 < (n:ℝ) := by positivity
    rw [show -Real.log (n:ℝ)*3 = -((3:ℕ)*Real.log (n:ℝ)) by norm_num; ring,
      Real.exp_neg,Real.exp_natCast_mul,Real.exp_log hh,mul_inv_cancel₀ (by positivity)]
  simpa only [map_one,map_mul,map_pow,map_natCast] using congrArg (algebraMap ℝ A) he

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] {b : Base A}
    {Q : System b ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A)}
    (m : Marker Q)

def J : A ⊗[ℝ] ↥(symmetricLevel hμ hcf 3) →ₗ[A] A ⊗[ℝ] ↥(localized P.menu.A) :=
  m.M.comp (levelInclude hμ hcf A 3)

def C : Module.End A (A ⊗[ℝ] ↥(symmetricLevel hμ hcf 3)) :=
  (levelProject hμ hcf A 3).comp (m.C.comp (levelInclude hμ hcf A 3))

theorem residue_J (y : A ⊗[ℝ] ↥(symmetricLevel hμ hcf 3)) :
    coefficient b.residue.toLinearMap (J hμ hcf h hs hk hf hL hr hn m y) =
      radialSection hμ hcf hL h.realized 3 (coefficient b.residue.toLinearMap y).val :=
  m.residue_section (symmetricLevel hμ hcf 3).subtype y

theorem residue_C (y : A ⊗[ℝ] ↥(symmetricLevel hμ hcf 3)) :
    coefficient b.residue.toLinearMap (C hμ hcf h hs hk hf hL hr hn m y) =
      Real.exp (-Real.log (n:ℝ)*3) • coefficient b.residue.toLinearMap y :=
  m.residue_factor (symmetricLevel hμ hcf 3).subtype (symmetricProjection hμ hcf 3).toLinearMap
    (fun x => symmetricProjection_self hμ hcf x) y

theorem small :
    b.Small 1 ((n:A)^3 • C hμ hcf h hs hk hf hL hr hn m - 1) := by
  intro y
  have ht := b.push (levelProject hμ hcf A 3) (m.Cbase (levelInclude hμ hcf A 3 y))
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul,
    levelProject_include] at ht
  have hv := (b.layer _ 1).smul_mem ((n:A)^3) ht
  change (n:A)^3 • (C hμ hcf h hs hk hf hL hr hn m y -
    algebraMap ℝ A (Real.exp (-Real.log (n:ℝ)*3)) • y) ∈ _ at hv
  rw [smul_sub,smul_smul,scale_cancel hn,one_smul] at hv
  exact hv

theorem nilpotent :
    ((n:A)^3 • C hμ hcf h hs hk hf hL hr hn m - 1)^b.order = 0 :=
  normalized_power b (small hμ hcf h hs hk hf hL hr hn m)

theorem unit : IsUnit (C hμ hcf h hs hk hf hL hr hn m) :=
  scale_unit b ((n:A)^3) _ (small hμ hcf h hs hk hf hL hr hn m)

end UniqueCFT.Report.Null.PairMarker
end
