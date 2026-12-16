module

public import UniqueCFT.Model.Report.Null.FamilyOrder
public import UniqueCFT.Model.Report.Null.PosteriorLaw
public import UniqueCFT.Model.Report.Null.EnergyShift
public import UniqueCFT.Lattice.Report.Arc.CubeEnergy

/-! The same normalized vacuum marker defines the mean of all
marked configurations. The real base is physical, whereas the
higher coordinates use only consistency of the report energy
and its spin and spatial symmetries. -/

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
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)

open Spatial
open _root_.UniqueCFT.Radial (central finite_level)

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000

variable {B : Base A} {q : A ⊗[ℝ] Space P.menu.A}
    {hμ hcf h hs hk hf hL hr hn}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn B q (Arc.report B D q))

include F in
private theorem vacuum_energy_shift
    (hp : Resampling.RegularEnergy w a q)
    {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (_root_.UniqueCFT.Radial.central.sample X)).mass (ι b) = (K X).mass b)
    (hR : ∀ (i : Site) x, shiftA A P.menu.A i ((F.system 0).R x) -
      (F.system 0).R (shiftA A P.menu.A (n • i) x) ∈ LinearMap.range (F.system 0).σ)
    (J : A ⊗[ℝ] ↥(level hcf.1 0) →ₗ[A] A)
    (hc : ∀ y, J ((F.marker 0).C y) = J y)
    (hS : ∀ x, J ((F.marker 0).L ((tableSpin P.menu.flip).baseChange A x)) =
      J ((F.marker 0).L x))
    (hI : ∀ x, J ((F.marker 0).L ((tableInvert ι).baseChange A x)) =
      J ((F.marker 0).L x))
    (i : Site) : ∀ x, J ((F.marker 0).L (shiftA A P.menu.A i x)) = J ((F.marker 0).L x) := by
  have := finite_level hμ hcf.1 0
  let m := F.marker 0
  obtain ⟨ht,hk'⟩ := m.toReadout.energy_difference hμ hcf h rfl (F.continuous 0)
    (F.invisible 0) hp i
  have hc' : B.Small 1 ((LinearMap.id : A →ₗ[A] A) - (1:A) • LinearMap.id) := by
    intro x
    rw [one_smul,sub_self,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  refine leading_invariant (L := J.comp m.L) (b := n) hc' ?_ ?_ ht
    (fun x => by rw [shiftA_pow]; exact hR i x)
    (shiftA_spin A i P.menu.flip) (shiftA_invert A i ι) hS hI
    (vacuum_no_leading hμ hcf h hs hk hf hL hr hn hi (F.system 0)) ?_
  · intro x
    rw [LinearMap.comp_apply,m.LR]
    exact hc _
  · intro x hx
    rw [LinearMap.comp_apply,m.toReadout.kill_range hx,map_zero]
  obtain ⟨k,hk'⟩ := hk'
  exact ⟨k,fun x => by rw [LinearMap.comp_apply,hk',map_zero]⟩

include F in
theorem LevelFamily.stationary
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (G : MenuAction Cube.action P.menu)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hneg : (Cube.action.relabel G.act Cube.negative).SymmetricRing w q) :
    ∃ ℓ : Arc.Local A P.menu.A →ₗ[A] A,
      StationaryLaw B w a q (Arc.Posterior.reverse w a q (Arc.report B D q))
        P.menu.flip (G.act Cube.negative) ℓ := by
  let m := F.marker 0
  have hu : Resampling.realPart B q ∈ D.inputs := hq.symm ▸ stationary_input hs hk hf
  have hv := Arc.Posterior.solved_report D hu hp.compatible ho
  have hS := hv.quotient_spin_energy ho (F.invisible 0) (F.reverse 0) hp hspin
  have hI := hv.quotient_negative_energy ho (F.invisible 0) (F.reverse 0) hp G hneg
  have hi := G.central_invariant hs hk hf ho
  have hc (y : level hcf.1 0) (hy : levelSpin hμ hcf 0 y = y) :
      ∃ c : ℝ, (realMode hμ hcf h hs hk hf hL hr hn 0).U y = c • Arc.one P.menu.A := by
    rw [realMode_section]
    exact section_zero_even hμ hcf hL h.realized y hy
  have hy : ∃ y, (realMode hμ hcf h hs hk hf hL hr hn 0).U y = Arc.one P.menu.A := by
    rw [realMode_section]
    exact section_unit hμ hcf hL h.realized
  have hunit : (F.system 0).R (Arc.unit A P.menu.A) = Arc.unit A P.menu.A := by
    rw [F.reverse,hv.reverse_unit]
  obtain ⟨J,hJ,hC,hJ₁,hJ₂⟩ := m.stationary_projection (F.normalized 0) a hS hI
    (G.flip _) (realMode_spin hμ hcf h hs hk hf hL hr hn 0) hc hy hunit
  rw [← F.reverse 0]
  refine ⟨J.comp m.L,hJ,fun x => ?_,?_,hJ₁,hJ₂,?_,?_,hp.compatible⟩
  · rw [LinearMap.comp_apply,m.LR,hC]
    rfl
  · exact vacuum_energy_shift F hp hi (fun i x => by
      rw [F.reverse,hv.shift hp ho,sub_self]
      exact Submodule.zero_mem _) J hC hJ₁ hJ₂
  · intro x hx
    rw [LinearMap.comp_apply,m.toReadout.kill_range ((F.invisible 0).symm ▸ hx),map_zero]
  intro _ c l
  exact F.continuous 0 c (l.comp (J.restrictScalars ℝ))

end UniqueCFT.Report.Null
end

