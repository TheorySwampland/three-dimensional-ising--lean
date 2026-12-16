module

public import UniqueCFT.Lattice.Signed.Window

/-!
# Fixed magnetic readings at diverging aspect ratio

The physical tests are held fixed before taking the scale limit.
The denominator is the square of the usual magnetic mixing scale.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory Filter IsingI.BoxHit QFTModel.Ising3D
open scoped Topology

def spinDet (ν : CriticalState) (F G H J : SpinConfiguration → ℝ) : ℝ :=
  spinCov ν F H * spinCov ν G J - spinCov ν F J * spinCov ν G H

def SinhDeterminant (ν : CriticalState) : Prop :=
  ∀ (p : NormalizationTest) (f g h k : RealTest),
    WindowTest 2 3 f → WindowTest 2 3 g → WindowTest (1/2) 1 h → WindowTest (1/2) 1 k →
    ∀ n m : ℕ → ℕ, Tendsto n atTop atTop → Tendsto (fun j => (m j:ℝ) / n j) atTop atTop →
      Tendsto (fun j =>
        spinDet ν (sinhReading ν p (n j) f) (sinhReading ν p (n j) g)
          (sinhReading ν p (m j) h) (sinhReading ν p (m j) k) /
          (density ν (m j) / density ν (n j))) atTop (𝓝 0)

end UniqueCFT.Mixing
end
