module

public import UniqueCFT.Lattice.Contact.LayerWire
public import UniqueCFT.Lattice.Contact.LayerPositive

/-! Pinning both replicas to plus is exactly the event that the local
agreement observable equals one at every site of the pinning set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open UniqueCFT.Erasure

variable {V : Type} [Fintype V] [DecidableEq V] {D J : Finset V}

/-- Indicator that an agreement observable takes value one on J. -/
def jointPlus (J : Finset V) (f : V → ℝ) : ℝ := if ∀ i ∈ J, f i = 1 then 1 else 0

theorem jointPlus_local (hj : J ⊆ D) (f h : V → ℝ) (he : ∀ i ∈ D, f i = h i) :
    jointPlus J f = jointPlus J h := by
  have he' : (∀ i ∈ J, f i = 1) ↔ ∀ i ∈ J, h i = 1 :=
    forall_congr' fun i => forall_congr' fun hi => by rw [he i (hj hi)]
  simp only [jointPlus, he']

theorem jointPlus_sector (J S : Finset V) (σ : V → Bool) :
    jointPlus J (fun i => onSector S i σ) = if J ⊆ S then plusTest J σ else 0 := by
  have he : (∀ i ∈ J, onSector S i σ = 1) ↔ J ⊆ S ∧ ∀ i ∈ J, σ i = true := by
    have h (i) : onSector S i σ = 1 ↔ i ∈ S ∧ σ i = true := by
      by_cases hi : i ∈ S <;> cases hσ : σ i <;> norm_num [onSector, hi, hσ, sgn]
    exact ⟨fun p => ⟨fun i hi => ((h i).mp (p i hi)).1, fun i hi => ((h i).mp (p i hi)).2⟩,
      fun p i hi => (h i).mpr ⟨p.1 hi, p.2 i hi⟩⟩
  by_cases h : J ⊆ S <;> simp only [jointPlus, he, h, plusTest, true_and, false_and, ↓reduceIte]

theorem jointPlus_layer (J : Finset V) (θ : Bool × V → Bool) :
    jointPlus J (jointSpin θ) =
      if (fun i : ↥(bothSheets J) => θ i.val) = (fun _ => true) then 1 else 0 := by
  have he (i : V) : jointSpin θ i = 1 ↔ θ (true, i) = true ∧ θ (false, i) = true := by
    unfold jointSpin
    cases θ (true, i) <;> cases θ (false, i) <;> norm_num [sgn]
  simp only [jointPlus, he, on_bothSheets]

variable (L : Bool × V → Bool × V → ℝ) (J : Finset V)

theorem layerSum_jointPlus (F : (Bool × V → Bool) → ℝ) :
    layerSum L (fun θ => jointPlus J (jointSpin θ) * F θ) =
      observed L (bothSheets J) (fun _ => true) F := by
  simp only [layerSum, observed, jointPlus_layer, ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  congr! 2

theorem layerSum_jointPlus_one :
    layerSum L (fun θ => jointPlus J (jointSpin θ)) =
      observed L (bothSheets J) (fun _ => true) (fun _ => 1) := by
  simpa only [mul_one] using layerSum_jointPlus L J (fun _ => 1)

theorem layerSum_jointPlus_ratio (x : V) :
    layerSum L (fun θ => jointPlus J (jointSpin θ) * jointSpin θ x) /
      layerSum L (fun θ => jointPlus J (jointSpin θ)) =
      (plusMean L (bothSheets J) (true, x) + plusMean L (bothSheets J) (false, x)) / 2 := by
  rw [layerSum_jointPlus, layerSum_jointPlus_one, plusMean, plusMean, ← add_div, div_right_comm]
  congr 1
  unfold observed
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun θ _ => by unfold jointSpin; split <;> ring

end UniqueCFT.Contact
end
