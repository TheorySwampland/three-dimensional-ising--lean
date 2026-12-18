module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated
public import StressTensor.Conservation.Isolate
public import StressTensor.TwoPoint.Geometry

/-! Extracting a stress polarization from a difference of two normalized
magnetic pairs. The scalar part is removed before dividing by the radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary

open Filter Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {k m : ℕ}

/-- Difference of two dyads, for unit orthogonal directions. -/
def shear (e f : Point 2) : Tensor := vecMulVec e e - vecMulVec f f

/-- Read a distinguished first stress insertion. -/
def head (K : MixedKernel) (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (p : Point 2) (H : Tensor) : ℝ :=
  K (k+1) m (Fin.cons p x) y (Fin.cons H A)

/-- A pair with its unit disconnected part removed. -/
def pair (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (p e : Point 2) (r : ℝ) : ℝ :=
  (2*r) ^ (2*Δ) * K k (m+2) x (Fin.cons (p+r • e) (Fin.cons (p-r • e) y)) A -
    K k m x y A

/-- The normalized connected term with center at zero. -/
def centered (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (e : Point 2) (r : ℝ) : ℝ :=
  (2*r) ^ (2*Δ) * K k (m+2) x (Fin.cons (r • e) (Fin.cons (-(r • e)) y)) A -
    K k m x y A

theorem pair_zero (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (e : Point 2) (r : ℝ) :
    pair Δ K x y A 0 e r = centered Δ K x y A e r := by
  simp only [pair, centered, zero_add, zero_sub]

/-- Only pointwise little-o of the radius is needed. -/
def Small (Δ : ℝ) (K : MixedKernel) : Prop :=
  ∀ {k m : ℕ} (x : Config 2 k) (y : Config 2 m), IsSeparated (Fin.cons 0 x) y →
    ∀ (A : Fin k → Tensor) (e : Point 2), radius e = 1 →
    Tendsto (fun r => centered Δ K x y A e r / r) (𝓝[>] 0) (𝓝 0)

/-- The same scalar coefficient is used in every background. -/
def Fusion (Δ : ℝ) (K : MixedKernel) (c : ℝ) : Prop :=
  ∀ {k m : ℕ} (x : Config 2 k) (y : Config 2 m) (p : Point 2),
    IsSeparated (Fin.cons p x) y → ∀ (A : Fin k → Tensor) (e f : Point 2),
    radius e = 1 → radius f = 1 → e ⬝ᵥ f = 0 →
    Tendsto (fun r => (pair Δ K x y A p e r - pair Δ K x y A p f r) / r^3)
      (𝓝[>] 0) (𝓝 (c * head K x y A p (shear e f)))

/-- Continuity is only requested at separated points. -/
def Regular (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (A : Fin k → Tensor),
    ContinuousOn (fun p : Config 2 k × Config 2 m => K k m p.1 p.2 A)
      {p | IsSeparated p.1 p.2}

end StressTensor.Primary
end
