module

public import UniqueCFT.Model.Report.Null.PairMarker
public import UniqueCFT.Model.Report.Null.CubeShift

/-! The normalized energy-three matrix preserves the even cubic
sector. Its section therefore has exactly the same invisible defect
as the full marker. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.PairMarker

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level symmetricLevel)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

omit [FiniteDimensional ℝ A] in
theorem included_fixed (g : Generator) (y : A ⊗[ℝ] ↥(symmetricLevel hμ hcf 3)) :
    (levelAction hμ hcf 3 g).baseChange A (levelInclude hμ hcf A 3 y) =
      levelInclude hμ hcf A 3 y := by
  induction y using TensorProduct.inductionOn with
  | tmul c v =>
    rw [levelInclude,LinearMap.baseChange_tmul,LinearMap.baseChange_tmul]
    exact congrArg (c ⊗ₜ[ℝ] ·) ((levelAction_fixed hμ hcf v.val).mp v.property g)
  | add u v hu hv => rw [map_add,map_add,hu,hv]

variable
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {B : Base A}
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A)}
    (m : Marker Q)
    (hm : ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn 3).scalar A).U y) = y)
    (M : MenuAction Cube.action P.menu) (ho : Odd n)
    {q : A ⊗[ℝ] Space P.menu.A}
    (hσ : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hR : Q.R = Arc.Posterior.reverse w a q (Arc.report B D q))
    (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hq : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report B D q))

include hm ho hσ hR hp hs' hq

include S

theorem included_C (y : A ⊗[ℝ] ↥(symmetricLevel hμ hcf 3)) :
    levelInclude hμ hcf A 3 (C hμ hcf h hs hk hf hL hr hn m y) =
      m.C (levelInclude hμ hcf A 3 y) := by
  let z := levelInclude hμ hcf A 3 y
  have hc (g : Generator) :
      m.C ((levelAction hμ hcf 3 g).baseChange A z) =
        (levelAction hμ hcf 3 g).baseChange A (m.C z) := by
    cases g with
    | parity =>
      exact (m.normalized_motion hm (S.quotient_spin_energy ho hσ hR hp hs')
        (realMode_spin hμ hcf h hs hk hf hL hr hn 3)).2 z
    | single i =>
      exact (m.normalized_motion hm
        (S.quotient_cube_energy ho hσ hR hp M _ (Cube.axis_square i) (hq _))
        (M.axis_section hμ hcf h hs hk hf hL hr hn ho i 3)).2 z
    | exchange i j hij =>
      exact (m.normalized_motion hm
        (S.quotient_cube_energy ho hσ hR hp M _ (Cube.exchange_square i j) (hq _))
        (M.exchange_section hμ hcf h hs hk hf hL hr hn ho i j 3)).2 z
  have hu (g : Generator) : (levelAction hμ hcf 3 g).baseChange A (m.C z) = m.C z :=
    (hc g).symm.trans (congrArg m.C (included_fixed hμ hcf g y))
  exact levelInclude_fixed hμ hcf A (m.C z) (hu .parity) (fun i => hu (.single i))
    (fun i j hij => hu (.exchange i j hij))

theorem motion (y : A ⊗[ℝ] ↥(symmetricLevel hμ hcf 3)) :
    Q.R (J hμ hcf h hs hk hf hL hr hn m y) -
      J hμ hcf h hs hk hf hL hr hn m (C hμ hcf h hs hk hf hL hr hn m y) ∈
      LinearMap.range Q.σ := by
  rw [J,LinearMap.comp_apply,LinearMap.comp_apply,
    included_C hμ hcf h hs hk hf hL hr hn m hm M ho hσ hR hp hs' hq S]
  exact m.RM _

end UniqueCFT.Report.Null.PairMarker
end
