module

public import StressTensor.Native.Cut.Coarse
public import StressTensor.Native.Cut.Project
public import StressTensor.Experiment.Centered
public import StressTensor.Local.Sine
import Mathlib.Tactic.FinCases

/-! Magnetic two-leg matrix elements are consequences of the same
bounded Fourier limits as the window. The diagonal limit agrees with
the chosen physical experiment, including its trace projection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open StressTensor.Native.Fourier
open QFTInfra.WightmanAxiom (WightmanFamily)
open Joint (probeScale)

variable {z : ℝ → NormalizationFactor} {W : WightmanFamily 2} {η : FieldLaw}
    {E : ExteriorForm η} {l : Values} {d : Stage}
    {f g : RealTest}

theorem Stage.Moments.sine (h : d.Moments ν z ρ l) (A : Tensor) (f : UnitTest) :
    l A true f = 0 := by
  apply tendsto_nhds_unique (h A true f)
  exact tendsto_const_nhds.congr fun n =>
    (Local.sine_cut ν z ρ A (d.pos n) (d.s n) d.M f.property.1).symm

theorem pair_geometry (he : Lower.Exterior 1 f g) : IsCompactFamily ![f,g] ∧
    ∀ i, ∀ y ∈ tsupport (![f,g] i : Point 2 → ℝ), 1/2 < ‖y‖ := by
  constructor
  · intro i
    fin_cases i
    · exact he.compact_f
    exact he.compact_g
  intro i y hy
  have hh : 1 < radius y := by
    fin_cases i
    · exact he.outside_f hy
    exact he.outside_g hy
  linarith only [hh,Shear.radius_bound y]

theorem Stage.Moments.pair (h : d.Moments ν z ρ l)
    (hlim : IsMagneticCFTLimit ν z μ W Δ) (hl : IsFullScalingLimit ν p η)
    (hm : Lower.Magnetic η Δ) (hE : Matches E (rescale (probeScale μ p)⁻¹ l))
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8) (hu : MassBound ν A) (he : Lower.Exterior 1 f g) :
    Tendsto (fun n => X ν z ρ ![f,g] A (d.R n) (d.s n) d.M)
      atTop (𝓝 ((probeScale μ p)^2 * E.eval A ⟨hm.vector f g, he.local hm⟩)) := by
  obtain ⟨_,hb⟩ := d.bounded ρ hu
  have ht := hE.pair hlim hl hm d.vanishes (h.original A) hb he
  obtain ⟨hc,ho⟩ := pair_geometry he
  refine ht.congr fun n => ?_
  have hG : Unit.magnetic z ![f,g] (d.R n) = Lower.Window.probes z (d.mesh n) f g := by
    funext σ
    simp only [Unit.magnetic, Fin.prod_univ_two, Lower.Window.probes, Stage.mesh]
    rfl
  obtain ⟨_,hF,_⟩ := Unit.magnetic_outer z (d.pos n) hc ho
  rw [← hG, X_eq ν (d.s n) A z ρ ![f,g] (d.pos n) d.M hi]
  exact source_pair (hF.memLp_two ν.val)

theorem reading_project (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ρ : RealTest) (hA : A.IsSymm) (f g : RealTest) :
    Experiment.reading ν z 2 (fun y => ρ y • A) ![f,g] =
    Experiment.reading ν z 2 (fun y => ρ y • project A) ![f,g] := by
  rw [Experiment.reading,Experiment.reading,Experiment.project_weight,Experiment.project_weight,
    project_trace,zero_div,zero_smul,sub_zero,project_apply,sym_of_symm hA]
  rfl

theorem pair_limit {d : ℕ → Stage} {l : ℕ → Values} {E : ℕ → ExteriorForm η}
    {β κ ω : ℝ} (hlim : IsMagneticCFTLimit ν z μ W Δ) (hl : IsFullScalingLimit ν p η)
    (hm : Lower.Magnetic η Δ) (hc : Experiment.Centered ν z β κ)
    (hi : ∀ y ∈ tsupport ⇑ρ, ‖y‖ < 1/8)
    (hω : 0 < ω) (hw : ω < 1) (hδ : Tendsto (fun j => (d j).δ) atTop (𝓝[>] 0))
    (hM : ∀ j, (d j).δ^(-ω) < (d j).M)
    (h : ∀ j, (d j).Moments ν z ρ (l j))
    (hE : ∀ j, Matches (E j) (rescale (probeScale μ p)⁻¹ (l j)))
    (he : Lower.Exterior 1 f g) (hA : A.IsSymm) :
    Tendsto (fun j => (probeScale μ p)^2 *
      (projected (E j)).eval A ⟨hm.vector f g, he.local hm⟩) atTop
      (𝓝 (Experiment.reading ν z 2 (fun y => ρ y • A) ![f,g])) := by
  obtain ⟨hfg,ho⟩ := pair_geometry he
  rw [reading_project ν z ρ hA]
  exact coarse (hc.coarse hi hfg ho (project_trace A) hω hw) hω hw
    (hc.compare ρ (project A) _ hi hfg ho) hc.spatial hc.translation hδ hM
    (fun j => (h j).pair hlim hl hm (hE j) hi (hc.mass (project A)) he)

end StressTensor.Native.Cut
end
