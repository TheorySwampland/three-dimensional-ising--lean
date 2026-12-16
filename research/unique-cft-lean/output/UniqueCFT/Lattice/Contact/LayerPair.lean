module

public import UniqueCFT.Lattice.Contact.LayerIntegral

/-! A residual FK pair is the average of the four choices of spin
layers. Outside the retained sector the average spin is exactly zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open RandomCurrent RandomCurrent.Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Erasure

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : RandomCurrent.Graph V E) (D : Finset V) (k : V → ℝ)

/-- Agreement-sector partition sum, in the common counting normalization. -/
theorem layer_partition :
    (∑ S ∈ D.powerset, Erasure.residual g D k S) =
      layerFactor D k * layerSum (network g D k) (fun _ => 1) := by
  simpa only [Erasure.residual, mul_one, spinAvg_weight, partition] using
    (layer_expansion g D k (fun _ => 1) (fun _ _ _ => rfl)).symm

private theorem sector_pair (S : Finset V) (x i : V) :
    spinAvg (fun σ => Mirror.weight g S σ * (onSector S x σ * onSector S i σ)) =
      g.Z S 0 * (if x ∈ S then fkConnection g S {x} {i} else 0) := by
  by_cases hx : x ∈ S
  · have he := spinAvg_reaches g hx i
    rw [bondTest_mass] at he
    rw [ite_eq_left hx, fkConnection, mul_div_cancel₀ _ (g.Z_pos S).ne']
    simpa only [onSector, hx, ↓reduceIte, reaches, mul_ite, mul_one, mul_zero] using he.symm
  · simp [onSector, hx, spinAvg]

theorem layer_pair_sum {x i : V} (hx : x ∈ D) (hi : i ∈ D) :
    residualSum g D k x {i} = layerFactor D k *
      layerSum (network g D k) (fun θ => jointSpin θ x * jointSpin θ i) := by
  have h := layer_expansion g D k (fun f => f x * f i)
    (fun _ _ he => by rw [he x hx, he i hi])
  rw [h, residualSum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [sector_pair, Erasure.residual]
  ring

omit [DecidableEq V] in
private theorem average_pair (L : Bool × V → Bool × V → ℝ) (x i : V) :
    average L 0 (fun θ => jointSpin θ x * jointSpin θ i) =
      (correlation L 0 (true, x) (true, i) + correlation L 0 (true, x) (false, i) +
       correlation L 0 (false, x) (true, i) + correlation L 0 (false, x) (false, i)) / 4 := by
  simp only [correlation, average, ← add_div, ← Finset.sum_add_distrib]
  rw [div_right_comm _ _ (4 : ℝ)]
  apply congrArg (· / part L 0)
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun θ _ => by unfold jointSpin; ring

/-- No sign condition on the interlayer interaction is needed for this
identity. Both endpoints lie in the physical domain. -/
theorem pair_layer_identity {x i : V} (hx : x ∈ D) (hi : i ∈ D) :
    residualSum g D k x {i} / (∑ S ∈ D.powerset, Erasure.residual g D k S) =
      (correlation (network g D k) 0 (true, x) (true, i) +
       correlation (network g D k) 0 (true, x) (false, i) +
       correlation (network g D k) 0 (false, x) (true, i) +
       correlation (network g D k) 0 (false, x) (false, i)) / 4 := by
  rw [layer_pair_sum g D k hx hi, layer_partition,
    mul_div_mul_left _ _ (layerFactor_pos D k).ne', layerSum_eq, layerSum_eq,
    average_const, one_mul, mul_div_cancel_right₀ _ (part_pos _ _).ne', average_pair]

end UniqueCFT.Contact
end
