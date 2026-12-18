module

public import StressTensor.Ward.Limit
public import UniqueCFT.Observation.Entropy.Sum

/-! A common interface for deleting the magnetic probes near one
center. The same constants apply before and after removing the noise. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound)
open UniqueCFT.Report.Response (size)
open StressTensor.Contact (reading)

variable {m : ℕ}

def weights (z : ℝ → NormalizationFactor) (a : ℝ) (f : Fin m → RealTest) :=
  fun i => meshWeight z a (f i)

def outside (o : Site) (n : ℕ) (v : Fin m → Site → ℝ) := fun i => farWeight o n (v i)

def probes (D : Finset Site) (b : Site → ℝ) (v : Fin m → Site → ℝ)
    (x : SpinConfiguration × Noise D) := observed D b v x.1 x.2

def magnetic (D : Finset Site) (v : Fin m → Site → ℝ) (σ : SpinConfiguration) :=
  ∏ i, reading D (v i) σ

structure Removal (ν : CriticalState) (D : Finset Site) (s : ℕ) (v : Fin m → Site → ℝ)
    (a C : ℝ) : Prop where
  full : L2Bound (ν.val.toMeasure.prod (noise D)) (probes D (Affine.strength ν s) v) C
  difference : ∀ o : Site, ∀ n : ℕ, s ≤ n → a*n ≤ 1 →
    L2Bound (ν.val.toMeasure.prod (noise D)) (fun x =>
      probes D (Affine.strength ν s) v x - probes D (Affine.strength ν s) (outside o n v) x)
      (C * (a*n)^(9/4:ℝ))
  mass : ∀ o : Site, ∀ n : ℕ, UniqueCFT.Report.Response.size ν (magnetic D (outside o n v)) ≤ C
  step : ∀ o : Site, ∀ n : ℕ, s ≤ n → a*n ≤ 1 →
    UniqueCFT.Report.Response.size ν (fun σ => magnetic D (outside o n v) σ - magnetic D (outside o (2*n) v) σ) ≤
      C * (a*n)^(9/4:ℝ)

end StressTensor.Ward
end
