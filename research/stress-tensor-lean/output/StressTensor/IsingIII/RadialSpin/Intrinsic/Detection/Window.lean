module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Window.Point
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Energy
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Detection.Stress

/-! One family of actual physical windows determines the radial
tensor after undoing the Wick phases. No component of a candidate
is assumed to be primary or to have a preferred reflection character. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.OPE.Buffered
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

open QuarterTurn (toSphere)

/-- Lower-index Wick correction of every component of a point. -/
def wickPoint (v : Fin 3 → Fin 3 → (toSphere h p ha).domain) (i j : Fin 3) :
    Sphere (Probe.law η p) :=
  conj (RealTime.phase i j) • point h p ha (v i j)

theorem wickPoint_energy (v : Fin 3 → Fin 3 → (toSphere h p ha).domain) (i j : Fin 3) :
    Energy (Probe.scale h p) 3 (wickPoint h p ha v i j) :=
  (point_energy h p ha (v i j)).smul _

theorem wickPoint_reads (v : Fin 3 → Fin 3 → (toSphere h p ha).domain)
    {b : FieldIdentity.Points R}
    (hb : ∀ i j, Tendsto (fun r => (timeHeat R).T 1 (contract h (v i j).val r))
      (𝓝[>] 0) (𝓝 (b i j))) :
    Reads h p ha (observation h b) (wickPoint h p ha v) := by
  intro n Y hY i j
  exact (inner_smul_right (embed (exterior h p ha Y)) (point h p ha (v i j))
    (conj (RealTime.phase i j))).trans
      (congrArg (conj (RealTime.phase i j) * ·) (point_pair h p ha (v i j) (hb i j) hY))

theorem detects_of_windows (D : RealTime.Source h p ha) (M : RealTime.Unit.Model η R p)
    (v : Fin 3 → Fin 3 → (toSphere h p ha).domain)
    {b : FieldIdentity.Points R}
    (hb : ∀ i j, Tendsto (fun r => (timeHeat R).T 1 (contract h (v i j).val r))
      (𝓝[>] 0) (𝓝 (b i j))) (hf : ScalarLaw box (observation h b)) :
    ∃! c : ℂ, FieldIdentity.Detects h b (RealTime.bT D M) c :=
  detects_of_reads h p ha D M (wickPoint_reads h p ha v hb) (wickPoint_energy h p ha v) hf

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
