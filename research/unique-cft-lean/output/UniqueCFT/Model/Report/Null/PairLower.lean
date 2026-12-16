module

public import UniqueCFT.Model.Report.Null.PairMarker
public import UniqueCFT.Lattice.Report.Null.LowerBase

/-! Lowering and differentiation commute with the fixed projection
onto the spin-even cubic subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.PairMarker

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight)
open _root_.UniqueCFT.Radial (symmetricLevel symmetricProjection level)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

section

variable {A B E H V : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup V] [Module ℝ V] (d : Arc.Differential A B)
    (i : V →ₗ[ℝ] H) (p : H →ₗ[ℝ] V) (M : A ⊗[ℝ] H →ₗ[A] A ⊗[ℝ] E)
    (T : Module.End A (A ⊗[ℝ] H))

private theorem lower_section :
    d.lowerMap (M.comp (i.baseChange A)) = (d.lowerMap M).comp (i.baseChange B) := by
  rw [d.lower_comp,lower_baseChange]

private theorem lower_operator :
    d.lowerMap ((p.baseChange A).comp (T.comp (i.baseChange A))) =
      (p.baseChange B).comp ((d.lowerMap T).comp (i.baseChange B)) := by
  rw [d.lower_comp,d.lower_comp,lower_baseChange,lower_baseChange]

private theorem dot_section :
    d.dotMap (M.comp (i.baseChange A)) = (d.dotMap M).comp (i.baseChange B) := by
  rw [d.dot_comp,lower_baseChange,dot_baseChange,LinearMap.comp_zero,add_zero]

private theorem dot_operator :
    d.dotMap ((p.baseChange A).comp (T.comp (i.baseChange A))) =
      (p.baseChange B).comp ((d.dotMap T).comp (i.baseChange B)) := by
  rw [d.dot_comp,dot_baseChange,LinearMap.zero_comp,zero_add,lower_baseChange,dot_section]

end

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
    {B : Type} [CommRing B] [Algebra ℝ B] (d : Arc.Differential A B)

theorem lower_J :
    d.lowerMap (J hμ hcf h hs hk hf hL hr hn m) =
      (d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A)) m.M).comp (levelInclude hμ hcf B 3) :=
  lower_section d (symmetricLevel hμ hcf 3).subtype m.M

theorem lower_C :
    d.lowerMap (C hμ hcf h hs hk hf hL hr hn m) =
      (levelProject hμ hcf B 3).comp ((d.lowerMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3)) m.C).comp (levelInclude hμ hcf B 3)) :=
  lower_operator d (symmetricLevel hμ hcf 3).subtype (symmetricProjection hμ hcf 3).toLinearMap m.C

theorem dot_J :
    d.dotMap (J hμ hcf h hs hk hf hL hr hn m) =
      (d.dotMap (H := ↥(level hcf.1 3)) (E := ↥(localized P.menu.A)) m.M).comp (levelInclude hμ hcf B 3) :=
  dot_section d (symmetricLevel hμ hcf 3).subtype m.M

theorem dot_C :
    d.dotMap (C hμ hcf h hs hk hf hL hr hn m) =
      (levelProject hμ hcf B 3).comp ((d.dotMap (H := ↥(level hcf.1 3)) (E := ↥(level hcf.1 3)) m.C).comp (levelInclude hμ hcf B 3)) :=
  dot_operator d (symmetricLevel hμ hcf 3).subtype (symmetricProjection hμ hcf 3).toLinearMap m.C

end UniqueCFT.Report.Null.PairMarker
end
