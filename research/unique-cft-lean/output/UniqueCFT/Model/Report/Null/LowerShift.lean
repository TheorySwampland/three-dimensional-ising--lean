module

public import UniqueCFT.Model.Report.Null.LowerGap
public import UniqueCFT.Model.Report.Null.LowerGenerator
public import UniqueCFT.Model.Report.Null.PhysicalUnit

/-! A positive marker of dimension at most three is translation
invariant after projection onto the spin-even cubic subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level finite_level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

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
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
    {Q : System B ((realMode hμ hcf h hs hk hf hL hr hn d).scalar A)}
    (m : Marker Q)
    (hm : ∀ y, m.L (((realMode hμ hcf h hs hk hf hL hr hn d).scalar A).U y) = y)
    (M : MenuAction Cube.action P.menu) (ho : Odd n)
    {q : A ⊗[ℝ] Space P.menu.A}
    (hσ : LinearMap.range Q.σ = Resampling.extended B w a q)
    (hR : Q.R = Arc.Posterior.reverse w a q (Arc.report B D q))
    (hp : Resampling.RegularEnergy w a q)
    (hs' : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hq : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    (S : Arc.Posterior.Solved w a q (Arc.report B D q))

include hm ho hσ hR hp hs' hq S

theorem lower_shift (hl : let _ := localTopology P.menu.A; ScalarRead
    (A := A) (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 d)) m.L)
    (hd : 0 < d) (hd' : d ≤ 3) (i : Site) :
    ∀ x, levelProject hμ hcf A d (m.L (shiftA A P.menu.A i x)) = levelProject hμ hcf A d (m.L x) := by
  have := finite_level hμ hcf.1 d
  obtain ⟨hc,hS,hI⟩ := mark_generators_level hμ hcf h hs hk hf hL hr hn m hm M ho hσ hR hp hs' hq S
  obtain ⟨ht,he⟩ := m.toReadout.energy_difference hμ hcf h rfl hl hσ hp i
  exact m.projected_shift_constant (b := n) (Arc.unit A P.menu.A)
    (physical_unit hμ hcf h hs hk hf hL hr hn m.toReadout hd hR S) (Arc.shift_unit i)
    (levelProject hμ hcf A d) (levelInclude hμ hcf A d) (levelProject_include hμ hcf A d)
    hc hS hI ht (fun x => by rw [hR,shiftA_pow,S.shift hp ho])
    (shiftA_spin A i P.menu.flip) (shiftA_invert A i (M.act Cube.negative))
    (lower_noLeading hμ hcf h hs hk hf hL hr hn Q (M.central_invariant hs hk hf ho) hd') he

end UniqueCFT.Report.Null
end
