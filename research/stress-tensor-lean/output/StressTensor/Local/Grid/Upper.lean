module

public import StressTensor.Local.Grid.Lift
public import StressTensor.Affine.Amplified.Block
public import UniqueCFT.Observation.MixtureInverse
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Uniform amplified second moments on the physical grid.  The estimate
holds for arbitrary masks, all common Hilbert-space embeddings and both
signs of the prescribed density moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open MeasureTheory ProbabilityTheory QFTModel.Ising3D
open UniqueCFT.Sharp UniqueCFT.Observation UniqueCFT.Observation.Mixture
open UniqueCFT.Overlap (varianceScale)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped RealInnerProductSpace

def weight (ν : CriticalState) (s : ℕ) (m : Finset Site) (i : Site) : ℝ :=
  if i ∈ m then amplitude ν s else 0

theorem weight_bound (ν : CriticalState) {s : ℕ} (hs : 0 < s) (m : Finset Site) (i : Site) :
    weight ν s m i ^ 2 ≤ 1 / varianceScale ν s := by
  rw [← amplitude_sq ν (Nat.cast_pos.mpr hs)]
  unfold weight
  split
  · exact le_rfl
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem volume_bound {s : ℕ} (hs : 0 < s) (L : ℕ) :
    ((Box s L).card : ℝ) ≤ (2 * (L:ℝ) + 1)^3 * (s:ℝ)^3 := by
  have he : ((Box s L).card : ℝ) = (2 * (⌊(s:ℝ)*L⌋₊:ℝ) + 1)^3 := box_card_cast _
  rw [he,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  linarith only [hs',Nat.floor_le (show 0 ≤ (s:ℝ)*L by positivity)]

theorem signal_full (ν : CriticalState) (s L : ℕ) :
    Affine.signal (Box s L) (weight ν s (Box s L)) =
      Affine.signal (Box s L) (Affine.strength ν s) := by
  have h : Affine.rawSignal (Box s L) (weight ν s (Box s L)) =
      Affine.rawSignal (Box s L) (Affine.strength ν s) := by
    funext σ
    ext i
    simp only [Affine.rawSignal,WithLp.ofLp_toLp,weight,ite_eq_left i.property,Affine.strength]
  rw [Affine.signal,Affine.signal,h]

universe u

theorem amplified (ν : CriticalState) (L : ℕ) (t : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ), 0 < s → ∀ (m : Finset Site)
      {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
      (U : Affine.Space (Box s L) →ₗᵢ[ℝ] E),
      RpowBound (stdGaussian E) (density (Affine.prior ν (Box s L))
        (fun i => t • U (Affine.signal (Box s L) (weight ν s m) i))) 2 K := by
  obtain ⟨K,_,hk⟩ := Affine.Amplified.density_bound ν one_pos t
  refine ⟨Real.exp (K * (2 * (L:ℝ) + 1) ^ 6),Real.exp_pos _,?_⟩
  intro s hs m E _ _ _ _ _ U
  have h := hk s (2 * L + 1) (by exact_mod_cast hs) (by linarith [Nat.cast_nonneg (α := ℝ) L])
    (Box s L) (weight ν s m) (volume_bound hs L) (fun i _ => weight_bound ν hs m i)
  refine Affine.Amplified.second_projected
    (fun i => t • Affine.signal (Box s L) (weight ν s m) i) _ (fun _ _ => rfl) ?_ h
  intro i j
  rw [← U.map_smul,← U.map_smul,U.inner_map_map]

theorem moments (ν : CriticalState) (L : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ), 0 < s → ∀ (m : Finset Site)
      {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
      (U : Affine.Space (Box s L) →ₗᵢ[ℝ] E),
      let P := density (Affine.prior ν (Box s L)) (U ∘ Affine.signal (Box s L) (weight ν s m))
      RpowBound (stdGaussian E) P β K ∧ RpowBound (stdGaussian E) P (-β) K := by
  obtain ⟨K,hK,h⟩ := amplified.{u} ν L (amplification β)
  refine ⟨K,hK,?_⟩
  intro s hs m E _ _ _ _ _ U
  exact rpowBound_of_amplified _ _ (Affine.prior_nonneg _ _) (Affine.prior_total _ _) hβ
    (h s hs m U)

theorem full_moments (ν : CriticalState) (L : ℕ) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ℕ), 0 < s →
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
      (U : Affine.Space (Box s L) →ₗᵢ[ℝ] E),
      let P := density (Affine.prior ν (Box s L))
        (U ∘ Affine.signal (Box s L) (Affine.strength ν s))
      RpowBound (stdGaussian E) P β K ∧ RpowBound (stdGaussian E) P (-β) K := by
  obtain ⟨K,hK,h⟩ := moments.{u} ν L hβ
  refine ⟨K,hK,?_⟩
  intro s hs E _ _ _ _ _ U
  rw [← signal_full]
  exact h s hs (Box s L) U

end StressTensor.Local.Grid
