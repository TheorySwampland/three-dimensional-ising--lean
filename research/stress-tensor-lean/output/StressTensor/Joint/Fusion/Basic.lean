module

public import StressTensor.Joint.Data
public import StressTensor.Primary.Basic
public import StressTensor.KernelScale.Basic

/-! One magnetic-pair vector, tested through the exterior of a fixed
cube. Both microscopic probes have their own smaller disjoint shells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open Filter MeasureTheory QFTInfra.Foundation Matrix
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {μ : FieldLaw}

/-- The two magnetic representatives use shells of physical radius r/16. -/
def ShellData.pairProduct (D : ShellData μ) (x e : Point 2) (r : ℝ) (φ : TemperedField) : ℝ :=
  D.magnetic (x + r • e) (r / 16) φ * D.magnetic (x - r • e) (r / 16) φ

open scoped Classical in
/-- A total L² representative. For positive r, strong one-slot limits
will imply the required square integrability. -/
def ShellData.pairVector (D : ShellData μ) (x e : Point 2) (r : ℝ) : Lp ℝ 2 μ.toMeasure :=
  if h : MemLp (D.pairProduct x e r) 2 μ.toMeasure then h.toLp _ else 0

def exterior (x : Point 2) (ρ : ℝ) : Set (Point 2) := {w | ρ < dist w x}

def ShellData.pairForecast (D : ShellData μ) (x e : Point 2) (r ρ : ℝ) : Lp ℝ 2 μ.toMeasure :=
  (KernelScale.space μ (exterior x ρ)).starProjection (D.pairVector x e r)

/-- Single-pair fusion in one common exterior record, without any
additional stress or magnetic insertions. -/
def ShellFusion (D : ShellData μ) (Δ c : ℝ) : Prop :=
  ∀ (x : Point 2) (ρ : ℝ), 0 < ρ → ∀ (e f : Point 2),
    radius e = 1 → radius f = 1 → e ⬝ᵥ f = 0 →
      Tendsto (fun r : ℝ => ((2 * r) ^ (2 * Δ) / r ^ 3) •
        (D.pairForecast x e r ρ - D.pairForecast x f r ρ))
        (𝓝[>] 0) (𝓝 (c • D.stress x ρ (Primary.shear e f)))

end StressTensor.Joint
end
