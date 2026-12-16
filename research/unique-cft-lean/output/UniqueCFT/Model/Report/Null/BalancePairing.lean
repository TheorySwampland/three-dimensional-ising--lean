module

public import UniqueCFT.Model.Report.Null.LevelPairing
import Mathlib.Tactic.Ring

/-! The Ward equation is needed only for the unsymmetrized two-point
function. Averaging the two orders preserves every balance equation
and fixes the real inner product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open _root_.UniqueCFT.Rigidity.Arc (RealJet)
open scoped Classical RealInnerProductSpace TensorProduct

variable {A : Type} [CommRing A] [Algebra ℝ A]

section

variable {E : Type} [AddCommGroup E] [Module A E] (H : E →ₗ[A] E →ₗ[A] A)

def symmetricPair : E →ₗ[A] E →ₗ[A] A :=
  algebraMap ℝ A (2:ℝ)⁻¹ • (H + H.flip)

theorem symmetricPair_apply (x y : E) :
    symmetricPair H x y = algebraMap ℝ A (2:ℝ)⁻¹ * (H x y + H y x) := rfl

theorem symmetricPair_balance {R : Type} [CommRing R] (ψ : A →+* R) {U : Module.End A E}
    (hb : ∀ x y, ψ (H (U x) y) = ψ (H x (U y))) (x y : E) :
    ψ (symmetricPair H x y) = ψ (symmetricPair H y x) ∧
    ψ (symmetricPair H (U x) y) = ψ (symmetricPair H x (U y)) := by
  constructor
  · rw [symmetricPair_apply,symmetricPair_apply,add_comm]
  · simp only [symmetricPair_apply,map_mul,map_add,hb]

theorem symmetricPair_real (r : A →ₐ[ℝ] ℝ) {x y : E} {c : ℝ}
    (h : r (H x y) = c) (k : r (H y x) = c) :
    r (symmetricPair H x y) = c := by
  rw [symmetricPair_apply,map_mul,map_add,r.commutes,h,k,Algebra.algebraMap_self_apply]
  ring

end

namespace LevelFamily

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A}
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b q T)

theorem pairing_of_balance
    {H : (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] (A ⊗[ℝ] ↥(scalarLevel hμ hcf)) →ₗ[A] A}
    (h₀ : ∀ u v, b.residue (H u v) =
      ⟪coefficient b.residue.toLinearMap u,coefficient b.residue.toLinearMap v⟫)
    (hu : ∀ t ≤ b.order-1, ∀ ψ : A →ₐ[ℝ] RealJet t, ∀ u v,
      ψ (H (F.scalarStep u) v) = ψ (H u (F.scalarStep v))) :
    F.Pairing := by
  refine ⟨symmetricPair H,?_,?_⟩
  · intro u v
    exact symmetricPair_real H b.residue (h₀ u v) ((h₀ v u).trans (real_inner_comm _ _))
  · intro t ht ψ
    exact symmetricPair_balance H ψ.toRingHom (U := F.scalarStep) (hu t ht ψ)

end LevelFamily
end UniqueCFT.Report.Null
end
