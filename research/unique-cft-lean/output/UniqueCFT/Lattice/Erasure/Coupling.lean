module

public import UniqueCFT.Lattice.Erasure.Projected
public import UniqueCFT.Lattice.Erasure.Switch

/-!
# One coupling for every patch of an observed surface

Read both the original positive-terminal spin and its corrected copy
through the same observation map. Their discrepancies are confined to
one FK cluster. This works for any collection of patches simultaneously,
including when several observed sites represent a single ambient vertex.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing UniqueCFT.Observation
open IsingI.Harnack (coupling)

variable {V E W : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : RandomCurrent.Graph V E) (h : V → ℝ) (x : V) (ρ : W → V) (U : Finset W)

/-- Push the cluster reversal coupling forward to the observed variables. -/
def reversedTable (u v : ↥U → Bool) : ℝ :=
  joint g h x (fun σ _ B =>
    if (fun i : ↥U => reverseRoot g x σ B (ρ i.val)) = u then
      (if (fun i : ↥U => σ (ρ i.val)) = v then 1 else 0) else 0)

theorem reversedTable_coupling :
    TableCoupling (projectedLaw (coupling g) h x false ρ U)
      (projectedLaw (coupling g) h x true ρ U) (reversedTable g h x ρ U) := by
  refine ⟨fun u v => joint_nonneg _ _ _ ?_, ?_, ?_⟩
  · intro σ τ B
    split_ifs <;> norm_num
  · intro u
    unfold reversedTable
    rw [joint_sum g h x (fun v σ _ B =>
      if (fun i : ↥U => reverseRoot g x σ B (ρ i.val)) = u then
        (if (fun i : ↥U => σ (ρ i.val)) = v then 1 else 0) else 0)]
    simp only [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero]
    simpa only [projectedLaw, mul_ite, mul_one, mul_zero] using
      joint_lower g h x (fun σ => if (fun i : ↥U => σ (ρ i.val)) = u then 1 else 0)
  · intro v
    unfold reversedTable
    rw [joint_sum g h x (fun u σ _ B =>
      if (fun i : ↥U => reverseRoot g x σ B (ρ i.val)) = u then
        (if (fun i : ↥U => σ (ρ i.val)) = v then 1 else 0) else 0)]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simpa only [projectedLaw, mul_ite, mul_one, mul_zero] using
      joint_upper g h x (fun σ => if (fun i : ↥U => σ (ρ i.val)) = v then 1 else 0)

private theorem joint_mul (F : (V → Bool) → (V → Bool) → Finset E → ℝ) (c : ℝ) :
    joint g h x F * c = joint g h x (fun σ τ B => F σ τ B * c) := by
  simp only [joint, opposite, Mixture.pairMean, bondTest, Finset.sum_mul, mul_assoc]

theorem reversedTable_test (F : (↥U → Bool) → (↥U → Bool) → ℝ) :
    (∑ u, ∑ v, reversedTable g h x ρ U u v * F u v) =
      joint g h x (fun σ _ B => F (fun i => reverseRoot g x σ B (ρ i.val))
        (fun i => σ (ρ i.val))) := by
  let L (u v : ↥U → Bool) (σ _ : V → Bool) (B : Finset E) :=
    if (fun i : ↥U => reverseRoot g x σ B (ρ i.val)) = u then
      (if (fun i : ↥U => σ (ρ i.val)) = v then F u v else 0) else 0
  have he (u v : ↥U → Bool) : reversedTable g h x ρ U u v * F u v = joint g h x (L u v) := by
    simp only [reversedTable, joint_mul, ite_mul, one_mul, zero_mul, L]
  simp_rw [he]
  have hu (u : ↥U → Bool) := joint_sum g h x (L u)
  simp_rw [hu]
  rw [joint_sum g h x (fun u σ τ B => ∑ v, L u v σ τ B)]
  simp only [L, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const_zero]

/-- Any patch disagreement witnesses a real open path from the terminal. -/
theorem patchDisagreement_le_hit (P : Finset W) :
    patchDisagreement (reversedTable g h x ρ U) P ≤
      opposite (coupling g) h x (hit g x (P.image ρ)) := by
  have he := reversedTable_test g h x ρ U (fun u v => if PatchDiff P u v then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  rw [patchDisagreement, he, hit, ← joint_bonds]
  apply joint_mono
  intro σ τ B
  split
  next hdiff =>
    obtain ⟨i, hi, hne⟩ := hdiff
    have hl : g.Linked B x (ρ i.val) :=
      Classical.byContradiction (fun hn => hne (reverseRoot_eq g x σ hn))
    have hc : fkConnects g {x} (P.image ρ) B :=
      ⟨x, Finset.mem_singleton_self _, _, Finset.mem_image_of_mem ρ hi, hl⟩
    exact le_of_eq (ite_eq_left hc).symm
  next => exact reaches_nonneg _ _ _ _

theorem exists_patch_coupling :
    ∃ π, TableCoupling (projectedLaw (coupling g) h x false ρ U)
      (projectedLaw (coupling g) h x true ρ U) π ∧
      ∀ P : Finset W, patchDisagreement π P ≤
        opposite (coupling g) h x (hit g x (P.image ρ)) :=
  ⟨reversedTable g h x ρ U, reversedTable_coupling g h x ρ U,
    patchDisagreement_le_hit g h x ρ U⟩

end UniqueCFT.Erasure

end
