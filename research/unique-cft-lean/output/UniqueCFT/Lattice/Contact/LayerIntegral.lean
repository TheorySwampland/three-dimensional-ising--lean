module

public import UniqueCFT.Lattice.Contact.Layer
public import UniqueCFT.Lattice.Erasure.Residual
public import UniqueCFT.Lattice.Erasure.Color
public import UniqueCFT.Lattice.Mixing.Replica

/-! Sector coordinates for a two-layer Ising network. The test reads
the arithmetic mean of the two spins at each site. It therefore vanishes
sitewise on the sector where the two layers disagree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Erasure

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : RandomCurrent.Graph V E) (D : Finset V) (k : V → ℝ)

/-- A layer with only the induced edges inside D and overlap restricted to D. -/
def network (p q : Bool × V) : ℝ :=
  layer (Wiring.couplingOn g D) (fun i => if i ∈ D then k i else 0) p q

/-- The signed agreement observable. -/
def jointSpin (θ : Bool × V → Bool) (i : V) : ℝ :=
  (DSS.sgn (θ (true, i)) + DSS.sgn (θ (false, i))) / 2

/-- Two copies as a single spin configuration. -/
def joinSpin : ((V → Bool) × (V → Bool)) ≃ (Bool × V → Bool) where
  toFun p v := if v.1 then p.1 v.2 else p.2 v.2
  invFun θ := (fun i => θ (true, i), fun i => θ (false, i))
  left_inv _ := rfl
  right_inv θ := by funext v; rcases v with ⟨_ | _, i⟩ <;> rfl

/-- The overlap contribution in the physical domain. -/
def overlap (σ τ : V → Bool) : ℝ :=
  Real.exp (∑ i ∈ D, k i * DSS.sgn (σ i) * DSS.sgn (τ i))

omit [DecidableEq E] in
theorem network_mass (σ τ : V → Bool) :
    DSS.mass (network g D k) 0 (joinSpin (σ, τ)) =
      Mirror.weight g D σ * Mirror.weight g D τ * overlap D k σ τ := by
  unfold network
  rw [show joinSpin (σ, τ) = fun p => if p.1 then σ p.2 else τ p.2 from rfl,
    mass_layer, weight_eq, Wiring.fieldWeight_eq_mass]
  congr 2
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

omit [Fintype V] in
theorem overlap_merge (S : Finset V) (σ τ : V → Bool) :
    overlap D k (merge S σ τ) (merge S σ (fun v => !τ v)) =
      Real.exp (∑ v ∈ D, k v) * Real.exp (-2 * ∑ v ∈ D \ S, k v) := by
  rw [overlap, ← Real.exp_add]
  apply congrArg Real.exp
  rw [Finset.sdiff_eq_filter, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [merge, hi, DSS.sgn_neg, mul_assoc, DSS.sgn_sq]
  ring

omit [Fintype V] in
theorem jointSpin_merge (S : Finset V) (σ τ : V → Bool) :
    jointSpin (joinSpin (merge S σ τ, merge S σ (fun v => !τ v))) =
      fun i => onSector S i σ := by
  funext i
  by_cases hi : i ∈ S <;> simp [jointSpin, joinSpin, merge, onSector, hi, DSS.sgn_neg]

/-- Unnormalized counting integral in the layered network. -/
def layerSum (L : Bool × V → Bool × V → ℝ) (F : (Bool × V → Bool) → ℝ) : ℝ :=
  ∑ θ, DSS.mass L 0 θ * F θ

theorem layerSum_eq (L : Bool × V → Bool × V → ℝ) (F : (Bool × V → Bool) → ℝ) :
    layerSum L F = DSS.average L 0 F * DSS.part L 0 := by
  rw [DSS.average_mul_part, layerSum]
  congr! 2

/-- The factor relating counting measure on the layers to the independent
fair-spin normalizations in the sector expansion. -/
def layerFactor : ℝ :=
  (2 : ℝ) ^ D.card / ((2 : ℝ) ^ Fintype.card V)^2 / Real.exp (∑ v ∈ D, k v)

omit [DecidableEq V] in
theorem layerFactor_pos : 0 < layerFactor D k := by unfold layerFactor; positivity

omit [DecidableEq E] in
private theorem layer_sum_count (F : (V → ℝ) → ℝ) :
    (2 : ℝ) ^ D.card * spinAvg (fun σ => spinAvg (fun τ =>
        Mirror.weight g D σ * Mirror.weight g D τ *
          (overlap D k σ τ * F (jointSpin (joinSpin (σ, τ)))))) =
    Real.exp (∑ v ∈ D, k v) * (layerFactor D k *
      layerSum (network g D k) (fun θ => F (jointSpin θ))) := by
  rw [layerSum, ← (joinSpin (V := V)).sum_comp, Fintype.sum_prod_type]
  simp only [spinAvg, network_mass, mul_assoc, ← Finset.sum_div]
  unfold layerFactor
  field_simp

/-- A local test of the agreement spins factors over the two sectors.
The overlap penalty, including its sign, is kept explicit. -/
theorem layer_expansion (F : (V → ℝ) → ℝ)
    (hF : ∀ f h, (∀ i ∈ D, f i = h i) → F f = F h) :
    layerFactor D k * layerSum (network g D k) (fun θ => F (jointSpin θ)) =
      ∑ S ∈ D.powerset, Real.exp (-2 * ∑ v ∈ D \ S, k v) *
        spinAvg (fun σ => Mirror.weight (doubled g) S σ * F (fun i => onSector S i σ)) *
        (doubled g).Z (D \ S) 0 := by
  let T (σ τ : V → Bool) := overlap D k σ τ * F (jointSpin (joinSpin (σ, τ)))
  have hT (σ τ τ' : V → Bool) (he : ∀ i ∈ D, τ i = τ' i) : T σ τ = T σ τ' := by
    unfold T
    apply congrArg₂ (· * ·)
    · apply congrArg Real.exp
      exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
    · apply hF
      intro i hi
      simp [jointSpin, joinSpin, he i hi]
  apply mul_left_cancel₀ (Real.exp_pos (∑ v ∈ D, k v)).ne'
  rw [← layer_sum_count, ← replica_expansion_of_local_right g D T hT, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [T, overlap_merge, jointSpin_merge]
  have hu (σ τ : V → Bool) :
      Mirror.weight (doubled g) S σ * Mirror.weight (doubled g) (D \ S) τ *
        (Real.exp (∑ v ∈ D, k v) * Real.exp (-2 * ∑ v ∈ D \ S, k v) *
          F (fun i => onSector S i σ)) =
      Real.exp (∑ v ∈ D, k v) * (Real.exp (-2 * ∑ v ∈ D \ S, k v) *
        (Mirror.weight (doubled g) S σ * F (fun i => onSector S i σ)) *
        Mirror.weight (doubled g) (D \ S) τ) := by ring
  simp only [hu, spinAvg_mul_left, spinAvg_weight, partition, spinAvg_mul_right]

end UniqueCFT.Contact
end
