module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Weight
public import StressTensor.IsingIII.RadialSpin.Odd.Balance.Linearity
import Mathlib.Tactic.Ring

/-! A weighted column of the tensor flux. Finite linear combinations
can be passed through either the radial column or the spatial weight. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {χ : RealTest} {ι : Type*} [Fintype ι]

def column (d : ℝ) (T : Fin 3 → Space μ) (s : ℝ) (χ : RealTest) (F G : Ambient μ)
    (w : Point 2 → ℝ) : ℝ :=
  ∑ i, ∫ x, bind (insertAt hμ hs d (T i) x s) F G * (w x * partialTest i χ x)

theorem mode_sum {V : ι → Space μ} (hV : ∀ k, Mode hs d (V k)) (c : ι → ℝ) :
    Mode hs d (∑ k, c k • V k) := by
  intro t ht
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, hV k t ht, smul_comm]

theorem column_zero (d s : ℝ) (χ : RealTest) (F G : Ambient μ) (w : Point 2 → ℝ) :
    column hμ hs d (fun _ => 0) s χ F G w = 0 := by
  have hz : Mode hs d (0 : Space μ) := by intro t _; rw [map_zero, smul_zero]
  have he := bind_smul_left (insert_bounded hμ hs hz 0 s) 0 F G
  simp only [insertAt, Submodule.coe_zero, map_zero, smul_zero, zero_mul] at he
  simp [column, insertAt, he]

/-- At each position the bounded insertion is linear on the energy level,
without any boundedness requirement on the two tests. -/
theorem bind_insert_sum {V : ι → Space μ} (hV : ∀ k, Mode hs d (V k))
    (x : Point 2) (s : ℝ) (F G : Ambient μ) (c : ι → ℝ) :
    bind (insertAt hμ hs d (∑ k, c k • V k) x s) F G =
      ∑ k, c k * bind (insertAt hμ hs d (V k) x s) F G := by
  let M : Submodule ℝ (Space μ) := {
    carrier := {v | Mode hs d v}
    zero_mem' := by intro t _; rw [map_zero, smul_zero]
    add_mem' := by
      intro v w hv hw t ht
      rw [map_add, hv t ht, hw t ht, smul_add]
    smul_mem' := by
      intro r v hv t ht
      rw [map_smul, hv t ht, smul_comm]
  }
  have hb (v : M) := insert_bounded hμ hs (show Mode hs d v.val from v.property) x s
  let L : M →ₗ[ℝ] ℝ := {
    toFun v := bind (insertAt hμ hs d v.val x s) F G
    map_add' v w := by
      rw [Submodule.coe_add, insertAt, Submodule.coe_add, map_add, smul_add]
      exact bind_add_left (hb v) (hb w) F G
    map_smul' r v := by
      rw [Submodule.coe_smul_of_tower, insertAt, Submodule.coe_smul_of_tower, map_smul, smul_comm]
      exact bind_smul_left (hb v) r F G
  }
  let B : ι → M := fun k => ⟨V k, hV k⟩
  have he := map_sum L (fun k => c k • B k) Finset.univ
  simp only [map_smul, smul_eq_mul] at he
  change bind (insertAt hμ hs d (∑ k, c k • B k).val x s) F G = _ at he
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at he
  exact he

private theorem column_integral (c : ι → ℝ) (f : ι → Fin 3 → Point 2 → ℝ)
    (hf : ∀ k i, Integrable (f k i) volume) (g : Fin 3 → Point 2 → ℝ)
    (he : ∀ i x, g i x = ∑ k, c k * f k i x) :
    (∑ i, ∫ x, g i x) = ∑ k, c k * ∑ i, ∫ x, f k i x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [he i]
  rw [integral_finsetSum _ fun k _ => (hf k i).const_mul (c k)]
  exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _

theorem column_sum {T : ι → Fin 3 → Space μ} {w : Point 2 → ℝ}
    (hT : ∀ k i, Mode hs d (T k i)) (s : ℝ) (hχ : HasCompactSupport ⇑χ)
    (F G : Ambient μ) (hw : Continuous w) (c : ι → ℝ) :
    column hμ hs d (fun i => ∑ k, c k • T k i) s χ F G w =
      ∑ k, c k * column hμ hs d (T k) s χ F G w := by
  refine column_integral c _ (fun k i => flux_integrable hμ hs (hT k i) s hχ F G hw i)
    (fun i x => bind (insertAt hμ hs d (∑ k, c k • T k i) x s) F G * (w x * partialTest i χ x))
    (fun i x => ?_)
  rw [bind_insert_sum hμ hs (fun k => hT k i), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

theorem column_weight_sum {T : Fin 3 → Space μ} {w : ι → Point 2 → ℝ}
    (hT : ∀ i, Mode hs d (T i)) (s : ℝ) (hχ : HasCompactSupport ⇑χ)
    (F G : Ambient μ) (hw : ∀ k, Continuous (w k)) (c : ι → ℝ) :
    column hμ hs d T s χ F G (fun x => ∑ k, c k * w k x) =
      ∑ k, c k * column hμ hs d T s χ F G (w k) := by
  refine column_integral c _ (fun k i => flux_integrable hμ hs (hT i) s hχ F G (hw k) i)
    (fun i x => bind (insertAt hμ hs d (T i) x s) F G *
      ((∑ k, c k * w k x) * partialTest i χ x)) (fun i x => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

variable {n : ℕ} (d : ℝ) (J : Index (n+2) → Space μ)
    (s : ℝ) (χ : RealTest) (u : Space μ) (G : Ambient μ)

theorem constantFlux_column (v : Index (n+1)) :
    constantFlux hμ hs d J s χ u G v =
      column hμ hs d (fun i => J (Fin.cons i v)) s χ (insertAt hμ hs Δ u 0 s) G (fun _ => 1) := by
  simp only [constantFlux, moment, slice, Fin.cons_self_tail, column]

theorem linearFlux_column (b : Fin 3) (v : Index (n+1)) :
    linearFlux hμ hs d J s χ u G (Fin.cons b v) =
      column hμ hs d (fun i => J (Fin.cons i v)) s χ (insertAt hμ hs Δ u 0 s) G
        (fun x => x b) := by
  simp only [linearFlux, moment, slice, Fin.tail_cons, Fin.cons_zero, column]
  change (∑ i, ∫ x, bind (insertAt hμ hs d (J (Fin.cons i (Fin.cons (v 0) (Fin.tail v)))) x s)
    (insertAt hμ hs Δ u 0 s) G * (x b * partialTest i χ x)) = _
  simp only [Fin.cons_self_tail]

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
