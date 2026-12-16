module

public import UniqueCFT.Model.Report.Null.LevelFixed
public import UniqueCFT.Model.Report.Null.PhysicalShift
public import UniqueCFT.Model.Report.Spatial.Section

/-! The degree-three projected readout is spin and inversion invariant.
On normalized finite-ring sections the marked matrix also commutes
with each generating spatial reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level central)
open _root_.UniqueCFT.Report.Radial (Step Weight)
open scoped Classical Topology TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

section

variable {A E N H V : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup H] [Module ℝ H]
    [AddCommGroup V] [Module ℝ V] {B : Base A}
    {D : Mode ℝ E N H} {P : System B (D.scalar A)}
    {S : Module.End ℝ E} {T : Module.End ℝ H} (m : Marker P)
    (hm : ∀ y, m.L ((D.scalar A).U y) = y)

include hm

theorem Marker.normalized_motion (hs : QuotientSymmetry P (S.baseChange A))
    (hu : ∀ y, S (D.U y) = D.U (T y)) :
    (∀ x, m.L (S.baseChange A x) = T.baseChange A (m.L x)) ∧
      ∀ y, m.C (T.baseChange A y) = T.baseChange A (m.C y) :=
  m.equivariant_mod hm _ (T.baseChange A) hs.commute hs.preserve
    (fun y => sub_eq_zero.mpr (base_section A hu y) ▸ Submodule.zero_mem _)

theorem Marker.normalized_project (hs : QuotientSymmetry P (S.baseChange A))
    (hu : ∀ y, S (D.U y) = D.U (T y)) (π : H →ₗ[ℝ] V) (hp : ∀ y, π (T y) = π y)
    (x : A ⊗[ℝ] E) : π.baseChange A (m.L (S.baseChange A x)) = π.baseChange A (m.L x) := by
  have hh : π.comp T = π := LinearMap.ext hp
  have he := congrArg (LinearMap.baseChange A) hh
  rw [LinearMap.baseChange_comp] at he
  rw [(m.normalized_motion hm hs hu).1]
  exact LinearMap.congr_fun he _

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
    {A : Type} [CommRing A] [Algebra ℝ A] {B : Base A}
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A)}
    (m : Marker Q)
    (hm : ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A).U y) = y)

include hm

theorem mark_spin (hS : QuotientSymmetry Q ((tableSpin P.menu.flip).baseChange A))
    (x : A ⊗[ℝ] ↥(localized P.menu.A)) :
    levelProject hμ hcf A 3 (m.L ((tableSpin P.menu.flip).baseChange A x)) =
      levelProject hμ hcf A 3 (m.L x) :=
  m.normalized_project hm hS (realMode_spin hμ hcf h hs hk hf hL hr hn 3)
    _ (symmetricProjection_spin hμ hcf) x

theorem mark_invert {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (_root_.UniqueCFT.Radial.central.sample X)).mass (ι b) = (K X).mass b)
    (hI : QuotientSymmetry Q ((tableInvert ι).baseChange A))
    (x : A ⊗[ℝ] ↥(localized P.menu.A)) :
    levelProject hμ hcf A 3 (m.L ((tableInvert ι).baseChange A x)) =
      levelProject hμ hcf A 3 (m.L x) :=
  m.normalized_project hm hI (realMode_invert hμ hcf h hs hk hf hL hr hn hi 3)
    _ (symmetricProjection_invert hμ hcf) x

theorem mark_projected (q : MenuAction Cube.action P.menu) (ho : Odd n)
    (hS : QuotientSymmetry Q ((tableSpin P.menu.flip).baseChange A))
    (hA : ∀ i, QuotientSymmetry Q ((Cube.action.reading q.act (Cube.axisReflection i)).baseChange A))
    (hE : ∀ i j, i ≠ j →
      QuotientSymmetry Q ((Cube.action.reading q.act (Cube.exchange i j)).baseChange A))
    (y : A ⊗[ℝ] ↥(level hcf.1 3)) :
    levelProject hμ hcf A 3 (m.C y) =
      levelProject hμ hcf A 3 (m.C (levelInclude hμ hcf A 3 (levelProject hμ hcf A 3 y))) := by
  refine levelProject_commute hμ hcf A m.C ?_ ?_ ?_ y
  · exact (m.normalized_motion hm hS (realMode_spin hμ hcf h hs hk hf hL hr hn 3)).2
  · exact fun i => (m.normalized_motion hm (hA i)
      (q.axis_section hμ hcf h hs hk hf hL hr hn ho i 3)).2
  · exact fun i j he => (m.normalized_motion hm (hE i j he)
      (q.exchange_section hμ hcf h hs hk hf hL hr hn ho i j 3)).2

end UniqueCFT.Report.Null
end
