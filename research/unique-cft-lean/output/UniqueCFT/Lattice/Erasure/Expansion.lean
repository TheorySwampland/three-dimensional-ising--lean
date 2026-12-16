module

public import UniqueCFT.Lattice.Erasure.Kernel
public import UniqueCFT.Lattice.Erasure.Pair
public import UniqueCFT.Lattice.Wiring.Connection

/-!
# Common-field expansion

The external field survives only at agreement sites. On their complement
the joint spin weight is precisely the free doubled interaction, allowing
arbitrary disagreement bond tests, including tests of the full cluster.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent Graph
open UniqueCFT.Mixing UniqueCFT.Mirror UniqueCFT.Observation
open IsingI.Harnack (coupling)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] in
theorem merge_agree (S : Finset V) (σ τ : V → Bool) (v : V) :
    merge S σ τ v = merge S σ (fun x => !τ x) v ↔ v ∈ S := by
  by_cases h : v ∈ S <;> simp [merge, h]

theorem dissent_merge (S : Finset V) (σ τ : V → Bool) :
    dissent (merge S σ τ) (merge S σ (fun x => !τ x)) = Finset.univ \ S := by
  ext v
  simp [merge_agree]

omit [Fintype V] in
theorem delta_merge (x : V) (S : Finset V) (σ τ : V → Bool) :
    delta x (merge S σ τ) (merge S σ (fun v => !τ v)) =
      if x ∈ S then 0 else DSS.sgn (τ x) := by
  by_cases h : x ∈ S <;> simp [delta, merge, h, DSS.sgn_neg]


variable (g : Graph V E) (h : V → ℝ)

theorem clusterTest_merge (F : Finset E → ℝ) (S : Finset V) (σ τ : V → Bool) :
    clusterTest g F (merge S σ τ) (merge S σ (fun x => !τ x)) =
      bondTest (doubled g) (Finset.univ \ S) F τ := by
  rw [clusterTest, dissent_merge]
  exact bondTest_local _ _ _ (fun _ hv => ite_eq_right (Finset.mem_sdiff.mp hv).2)

/-- The doubled common field restricted to the agreement sector. -/
def fieldFactor (S : Finset V) (σ : V → Bool) : ℝ :=
  Real.exp (∑ v ∈ S, 2 * h v * DSS.sgn (σ v))

/-- Unnormalized partition function of the agreement sector. -/
def fieldZ (S : Finset V) : ℝ :=
  spinAvg (fun σ => Mirror.weight (doubled g) S σ * fieldFactor h S σ)

/-- Both copies are normalized relative to fair spins. -/
def pairNorm : ℝ :=
  2 ^ Fintype.card V * (spinAvg (DSS.mass (coupling g) h)) ^ 2

/-- Sector weights for an arbitrary observable of the free disagreement graph. -/
def sectorTest (x : V) (F : Finset E → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.powerset, fieldZ g h S *
    (if x ∈ S then 0 else
      ∑ B ∈ ((doubled g).edges (Finset.univ \ S)).powerset,
        fkMass (doubled g) (Finset.univ \ S) B * F B)

omit [DecidableEq E] in
theorem pairNorm_pos : 0 < pairNorm g h := by
  have hz : 0 < spinAvg (DSS.mass (coupling g) h) :=
    div_pos (Finset.sum_pos (fun _ _ => DSS.mass_pos _ _ _) Finset.univ_nonempty) (by positivity)
  unfold pairNorm
  exact mul_pos (by positivity) (sq_pos_of_pos hz)

omit [DecidableEq E] in
theorem fieldZ_pos (S : Finset V) : 0 < fieldZ g h S :=
  div_pos (Finset.sum_pos (fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _))
    Finset.univ_nonempty) (by positivity)

private def singleField (σ : V → Bool) := Real.exp (∑ v, h v * DSS.sgn (σ v))

omit [DecidableEq E] in
private theorem mass_factor (σ : V → Bool) :
    DSS.mass (coupling g) h σ = Mirror.weight g Finset.univ σ * singleField h σ := by
  rw [weight_eq, Wiring.fieldWeight_eq_mass, Wiring.couplingOn_univ]
  simpa only [zero_add, singleField] using DSS.mass_field_add (coupling g) 0 h σ

private theorem field_merge (S : Finset V) (σ τ : V → Bool) :
    singleField h (merge S σ τ) * singleField h (merge S σ (fun x => !τ x)) =
      fieldFactor h S σ := by
  rw [singleField, singleField, ← Real.exp_add, ← Finset.sum_add_distrib, fieldFactor]
  apply congrArg Real.exp
  conv_rhs =>
    arg 1
    rw [show S = Finset.univ.filter (· ∈ S) by ext; simp]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S <;> simp [merge, hv, DSS.sgn_neg]
  ring

omit [DecidableEq E] in
private theorem norm_independent (F : (V → Bool) → (V → Bool) → ℝ) :
    (spinAvg (DSS.mass (coupling g) h)) ^ 2 * independent (coupling g) h F =
      spinAvg (fun σ => spinAvg (fun τ => DSS.mass (coupling g) h σ *
        DSS.mass (coupling g) h τ * F σ τ)) := by
  let J := IsingI.Harnack.coupling g
  have he : (∑ σ, DSS.mass J h σ) = DSS.part J h := by unfold DSS.part; congr! 2
  rw [spinAvg, he, independent, Mixture.pairMean]
  simp only [spinAvg, Gibbs.prior, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hz := DSS.part_pos (coupling g) h
  dsimp only [J]
  field_simp

omit [DecidableEq E] in
/-- Replica expansion with no locality restrictions, on the full graph. -/
theorem common_field_expansion (F : (V → Bool) → (V → Bool) → ℝ) :
    pairNorm g h * independent (coupling g) h F =
      ∑ S ∈ Finset.univ.powerset, spinAvg (fun σ => spinAvg (fun τ =>
        (Mirror.weight (doubled g) S σ * fieldFactor h S σ) *
        (Mirror.weight (doubled g) (Finset.univ \ S) τ *
          F (merge S σ τ) (merge S σ (fun x => !τ x))))) := by
  let K (σ τ : V → Bool) := singleField h σ * singleField h τ * F σ τ
  have hK (σ τ τ' : V → Bool) (e : ∀ v ∈ Finset.univ, τ v = τ' v) : K σ τ = K σ τ' := by
    rw [funext (fun v => e v (Finset.mem_univ _))]
  have he := replica_expansion_of_local_right g Finset.univ K hK
  rw [Finset.card_univ] at he
  rw [pairNorm, mul_assoc, norm_independent]
  refine Eq.trans ?_ (he.symm.trans ?_)
  · refine congrArg (_ * ·) (congrArg spinAvg (funext fun σ =>
      congrArg spinAvg (funext fun τ => ?_)))
    rw [mass_factor, mass_factor]
    unfold K
    ring
  · refine Finset.sum_congr rfl fun S _ => congrArg spinAvg (funext fun σ =>
      congrArg spinAvg (funext fun τ => ?_))
    unfold K
    rw [field_merge]
    ring

/-- The terminal orientation cancels from the law of the uncolored
disagreement bonds. This formula uses no positivity of the field. -/
theorem opposite_eq_sectorTest (x : V) (F : Finset E → ℝ) :
    pairNorm g h * (2 * pinProb (coupling g) h x true * pinProb (coupling g) h x false *
      opposite (coupling g) h x (clusterTest g F)) = sectorTest g h x F := by
  rw [← independent_dissent _ _ _ _ (clusterTest_symm g F), common_field_expansion, sectorTest]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [ne_eq, merge_agree, clusterTest_merge]
  by_cases hx : x ∈ S
  · simp [hx, spinAvg]
  · simp only [hx, not_false_eq_true, ↓reduceIte, spinAvg_mul_left, bondTest_mass]
    exact spinAvg_mul_right _ _

end UniqueCFT.Erasure

end
