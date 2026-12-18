module

public import StressTensor.Native.Basic

/-! Build the exterior form by taking scalar limits of genuine interior
windows. The norm bound is needed only for the limiting functional.
There is no uniform ambient norm assumption on the shrinking windows. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

namespace ExteriorForm

variable {ι : Type*} {l : Filter ι} [l.NeBot]
    (F : ι → Tensor →ₗ[ℝ] Ambient μ) (L : Tensor → Outer μ → ℝ)
    (hF : ∀ A, ∀ᶠ i in l, F i A ∈ localSpace μ (inside 1))
    (hlim : ∀ A (G : Outer μ), Tendsto (fun i => ⟪F i A,G.val⟫) l (𝓝 (L A G)))
    (hb : ∀ A, ∃ C : ℝ, ∀ G : Outer μ, |L A G| ≤ C * ‖G‖)

include hlim in
theorem right_add (A : Tensor) (G H : Outer μ) :
    L A (G+H) = L A G + L A H := by
  exact tendsto_nhds_unique (hlim A (G+H))
    (((hlim A G).add (hlim A H)).congr fun i => (inner_add_right _ G.val H.val).symm)

include hlim in
theorem right_smul (A : Tensor) (c : ℝ) (G : Outer μ) :
    L A (c • G) = c * L A G := by
  exact tendsto_nhds_unique (hlim A (c • G))
    (((hlim A G).const_mul c).congr fun i => (real_inner_smul_right _ G.val c).symm)

include hlim in
theorem left_add (A B : Tensor) (G : Outer μ) :
    L (A+B) G = L A G + L B G := by
  exact tendsto_nhds_unique (hlim (A+B) G)
    (((hlim A G).add (hlim B G)).congr fun i => by rw [map_add, inner_add_left])

include hlim in
theorem left_smul (c : ℝ) (A : Tensor) (G : Outer μ) :
    L (c • A) G = c * L A G := by
  exact tendsto_nhds_unique (hlim (c • A) G)
    (((hlim A G).const_mul c).congr fun i => by rw [map_smul, real_inner_smul_left])

include hlim hb in
def testMap (A : Tensor) : Outer μ →L[ℝ] ℝ :=
  let f : Outer μ →ₗ[ℝ] ℝ :=
    ⟨⟨L A, right_add F L hlim A⟩, right_smul F L hlim A⟩
  f.mkContinuousOfExistsBound (by simpa only [Real.norm_eq_abs, f, LinearMap.coe_mk, AddHom.coe_mk] using hb A)

include hF hlim hb in
def of_limits : ExteriorForm μ where
  eval := {
    toFun := testMap F L hlim hb
    map_add' := fun A B => ContinuousLinearMap.ext (left_add F L hlim A B)
    map_smul' := fun c A => ContinuousLinearMap.ext (left_smul F L hlim c A) }
  localize := by
    intro A G hG
    change L A G = 0
    exact tendsto_nhds_unique (hlim A G)
      (tendsto_const_nhds.congr' ((hF A).mono fun i hi => (hG _ hi).symm))

@[simp] theorem of_limits_eval (A : Tensor) (G : Outer μ) :
    (of_limits F L hF hlim hb).eval A G = L A G := rfl

end ExteriorForm
end StressTensor.Native
end
