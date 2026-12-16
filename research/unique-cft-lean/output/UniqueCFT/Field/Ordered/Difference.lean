module

public import UniqueCFT.Field.Ordered.Limit
import Mathlib.Analysis.Normed.Group.Bounded

/-! A common compact envelope and convergence away from time
collisions suffice to approximate a bulk monomial in L². -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open Set Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {n : ℕ}
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)]

theorem tendsto_combination (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : ∀ j, ι j → Fin n → RealTest) (c : ∀ j, ι j → ℂ)
    (g : Fin n → RealTest) (hg : ∀ i, HasCompactSupport (⇑(g i)))
    (hf : ∀ j i k, HasCompactSupport (⇑(f j i k)))
    {C : ℝ} (hb : ∀ j x, ‖coefficient (f j) (c j) x‖ ≤ C)
    {K : Set (Config 2 n)} (hK : IsCompact K)
    (hs : ∀ j x, x ∉ K → coefficient (f j) (c j) x = 0)
    (hg' : ∀ x, x ∉ K → tensor g x = 0)
    (ht : ∀ x : Config 2 n, Function.Injective (fun i => x i 0) →
      Tendsto (fun j => coefficient (f j) (c j) x) atTop (𝓝 (tensor g x))) :
    Tendsto (fun j => combination hμ (f j) (c j)) atTop (𝓝 (monomial hμ g)) := by
  have hc : Continuous (tensor g) := Complex.continuous_ofReal.comp
    (continuous_finsetProd _ fun i _ => (g i).continuous.comp (continuous_apply i))
  obtain ⟨B, hB⟩ := (tensor_compact _ hg).exists_bound_of_continuous hc
  let F (j : ℕ) : Option (ι j) → Fin n → RealTest := fun t => t.elim g (f j)
  let d (j : ℕ) : Option (ι j) → ℂ := fun t => t.elim (-1) (c j)
  have hcomp (j : ℕ) (i : Option (ι j)) (k : Fin n) : HasCompactSupport (⇑(F j i k)) := by
    cases i with
    | none => exact hg k
    | some i => exact hf j i k
  have he (j : ℕ) (x : Config 2 n) :
      coefficient (F j) (d j) x = coefficient (f j) (c j) x - tensor g x := by
    simp only [coefficient, Fintype.sum_option, F, d, Option.elim, neg_one_mul, sub_eq_add_neg]
    exact add_comm _ _
  have h₀ : 0 ≤ C + B :=
    add_nonneg ((norm_nonneg _).trans (hb 0 0)) ((norm_nonneg _).trans (hB 0))
  have ht' := tendsto_combination_zero hμ F d hcomp h₀
    (fun j x => (he j x).symm ▸ (norm_sub_le _ _).trans (add_le_add (hb j x) (hB x))) hK
    (fun j x hx => by rw [he, hs j x hx, hg' x hx, sub_zero])
    (fun x hx => by
      simpa only [he, sub_self] using (ht x hx).sub_const (tensor g x))
  have hw (j : ℕ) :
      combination hμ (F j) (d j) = combination hμ (f j) (c j) - monomial hμ g := by
    simp only [combination, Fintype.sum_option, F, d, Option.elim, neg_smul, one_smul, sub_eq_add_neg]
    exact add_comm _ _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [hw] using tendsto_zero_iff_norm_tendsto_zero.mp ht'

end UniqueCFT.OrderedTest
end
