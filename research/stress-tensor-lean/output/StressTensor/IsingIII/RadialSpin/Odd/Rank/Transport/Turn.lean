module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action

/-! The ambient action of a coordinate rotation and its simultaneous action
on the current, the centered scalar insertion and the exterior test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)

def turnLp (i j : Fin 3) (t : ℝ) : Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  (reflectLp hμ (planeNormal i j t)).comp (reflectLp hμ (axis j))

theorem turnLp_apply (i j : Fin 3) (t : ℝ) (G : Ambient μ) :
    turnLp hμ i j t G = reflectLp hμ (planeNormal i j t) (reflectLp hμ (axis j) G) := rfl

theorem turnLp_val (i j : Fin 3) (t : ℝ) (x : Space μ) :
    (turn hμ i j t x).val = turnLp hμ i j t x.val := rfl

theorem turnLp_inside (i j : Fin 3) (t : ℝ) {r : ℝ} {F : Ambient μ}
    (hF : F ∈ localSpace μ (inside r)) :
    turnLp hμ i j t F ∈ localSpace μ (inside r) :=
  reflectLp_inside hμ _ (reflectLp_inside hμ _ hF)

theorem turnLp_outside (i j : Fin 3) (t : ℝ) {r : ℝ} {G : Ambient μ}
    (hG : G ∈ localSpace μ (outside r)) :
    turnLp hμ i j t G ∈ localSpace μ (outside r) :=
  reflectLp_outside hμ _ (reflectLp_outside hμ _ hG)

theorem turnLp_insert (d : ℝ) (i j : Fin 3) (t : ℝ) (u : Space μ) (x : Point 2) (s : ℝ) :
    turnLp hμ i j t (insertAt hμ hs d u x s) =
      insertAt hμ hs d (turn hμ i j t u) (planeTurn i j t x) s := by
  rw [turnLp_apply, insert_reflect, insert_reflect]
  rfl

theorem turnLp_center {u : Space μ} (hv : ∀ w, reflect hμ w u = u)
    (i j : Fin 3) (t s : ℝ) :
    turnLp hμ i j t (insertAt hμ hs Δ u 0 s) = insertAt hμ hs Δ u 0 s := by
  rw [turnLp_insert, turn_apply, hv, hv, planeTurn, mirror_zero, mirror_zero]

theorem bind_insert_turn {f : Space μ} (hf : Mode hs d f) (i j : Fin 3) (t : ℝ)
    (x : Point 2) (s : ℝ) (F G : Ambient μ) :
    bind (insertAt hμ hs d (turn hμ i j t f) (planeTurn i j t x) s)
        (turnLp hμ i j t F) (turnLp hμ i j t G) =
      bind (insertAt hμ hs d f x s) F G := by
  rw [turn_apply, planeTurn, turnLp_apply, turnLp_apply,
    bind_insert_reflect hμ hs (hf.reflect_mode hμ _), bind_insert_reflect hμ hs hf]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
