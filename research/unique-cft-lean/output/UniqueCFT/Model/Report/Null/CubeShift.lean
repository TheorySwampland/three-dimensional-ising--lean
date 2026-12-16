module

public import UniqueCFT.Model.Report.Null.SymmetricMark
public import UniqueCFT.Lattice.Report.Arc.CubeEnergy
public import UniqueCFT.Model.Report.Null.EnergyShift
public import UniqueCFT.Lattice.Report.Arc.ShiftRule
public import UniqueCFT.Lattice.Report.Arc.PosteriorLimit

/-! The translation statement for a regular symmetric energy jet.
Only the common parity and cubic invariances of its coefficient
readings are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Radial (level)
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open scoped Classical Topology TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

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
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {B : Base A}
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

include S in
theorem mark_generators_energy :
    (∀ y, levelProject hμ hcf A 3 (m.C y) =
      levelProject hμ hcf A 3 (m.C (levelInclude hμ hcf A 3 (levelProject hμ hcf A 3 y)))) ∧
    (∀ x, levelProject hμ hcf A 3 (m.L ((tableSpin P.menu.flip).baseChange A x)) =
      levelProject hμ hcf A 3 (m.L x)) ∧
    ∀ x, levelProject hμ hcf A 3
      (m.L ((tableInvert (M.act Cube.negative)).baseChange A x)) =
      levelProject hμ hcf A 3 (m.L x) := by
  have hS := S.quotient_spin_energy ho hσ hR hp hs'
  have hI := S.quotient_negative_energy ho hσ hR hp M (hq _)
  have hi := M.central_invariant hs hk hf ho
  exact ⟨mark_projected hμ hcf h hs hk hf hL hr hn m hm M ho hS
    (fun i => S.quotient_cube_energy ho hσ hR hp M _ (Cube.axis_square i) (hq _))
    (fun i j _ => S.quotient_cube_energy ho hσ hR hp M _ (Cube.exchange_square i j) (hq _)),
    mark_spin hμ hcf h hs hk hf hL hr hn m hm hS,
    mark_invert hμ hcf h hs hk hf hL hr hn m hm hi hI⟩

variable (hl : let _ := localTopology P.menu.A; ScalarRead
  (A := A) (E := ↥(localized P.menu.A)) (H := ↥(level hcf.1 3)) m.L)

include hl

include S in
theorem projected_posterior_shift_energy (i : Site) :
    ∀ x, levelProject hμ hcf A 3 (m.L (shiftA A P.menu.A i x)) = levelProject hμ hcf A 3 (m.L x) := by
  obtain ⟨hc,hS,hI⟩ := mark_generators_energy hμ hcf h hs hk hf hL hr hn m hm M ho hσ hR hp hs' hq S
  have ht (k : Site) (x) :
      shiftA A P.menu.A k (Q.R x) - Q.R (shiftA A P.menu.A (n • k) x) ∈
        LinearMap.range Q.σ := by
    rw [hR,S.shift hp ho,sub_self]
    exact Submodule.zero_mem _
  exact physical_projected_shift_energy hμ hcf h hs hk hf hL hr hn m hl hσ hp
    (M.central_invariant hs hk hf ho) ht (levelProject hμ hcf A 3) (levelInclude hμ hcf A 3)
    (levelProject_include hμ hcf A 3) hc hS hI i

theorem actual_projected_shift_energy (hu : Resampling.realPart B q = encoded P μ K w a)
    (i : Site) :
    ∀ x, levelProject hμ hcf A 3 (m.L (shiftA A P.menu.A i x)) = levelProject hμ hcf A 3 (m.L x) := by
  have hu' : Resampling.realPart B q ∈ D.inputs := hu.symm ▸ stationary_input hs hk hf
  have S := Arc.Posterior.solved_report D hu' hp.compatible ho
  exact projected_posterior_shift_energy hμ hcf h hs hk hf hL hr hn m hm M ho hσ hR hp hs' hq S hl i

end UniqueCFT.Report.Null
end
