module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Transport.Turn
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Transport.Geometry
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Shape.Column
import StressTensor.IsingIII.RadialSpin.Odd.Rank.Turn.Cons
import Mathlib.Tactic.Ring

/-! Transport of a weighted column. Both ambient tests can be arbitrary.
The first tensor slot contracts against the gradient of the radial cutoff. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {n : ℕ} {J : Index (n+1) → Space μ} {χ : RealTest} {i j : Fin 3}

theorem column_turn {V K : Fin 3 → Space μ} (hV : ∀ a, Mode hs d (V a))
    (hK : ∀ b, Mode hs d (K b)) (hχ : Cutoff χ) (s : ℝ) (F G : Ambient μ)
    {w : Point 2 → ℝ} (hw : Continuous w) (t : ℝ)
    (ht : ∀ a, turn hμ i j t (V a) = ∑ b, planeTurn i j t (axis a) b • K b) :
    column hμ hs d K s χ (turnLp hμ i j t F) (turnLp hμ i j t G) w =
      column hμ hs d V s χ F G (w ∘ planeTurn i j t) := by
  have h₁ (b : Fin 3) := flux_integrable hμ hs (hK b) s hχ.compact
    (turnLp hμ i j t F) (turnLp hμ i j t G) hw b
  have h₂ (a : Fin 3) := flux_integrable hμ hs (hV a) s hχ.compact F G
    (hw.comp (planeTurn_continuous i j t)) a
  unfold column
  rw [← integral_finsetSum _ (fun b _ => h₁ b), ← integral_finsetSum _ (fun a _ => h₂ a),
    ← planeTurn_integral i j t]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Function.comp_apply, planeTurn_partial i j t hχ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← bind_insert_turn hμ hs (hV a) i j t, ht, bind_insert_sum hμ hs hK, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Free slots rotate tensorially while the scalar weight is pulled back. -/
theorem column_rotate (hJ : Covariant hμ J) (hm : ∀ v, Mode hs d (J v))
    (hχ : Cutoff χ) (s : ℝ) (F G : Ambient μ) {w : Point 2 → ℝ} (hw : Continuous w)
    (hij : i < j) (t : ℝ) (v : Index n) :
    rotate i j t (fun z => column hμ hs d (fun b => J (Fin.cons b z)) s χ
        (turnLp hμ i j t F) (turnLp hμ i j t G) w) v =
      column hμ hs d (fun a => J (Fin.cons a v)) s χ F G (w ∘ planeTurn i j t) := by
  let T := fun (z : Index n) (b : Fin 3) => J (Fin.cons b z)
  let c := fun z : Index n => ∏ k, planeTurn i j t (axis (v k)) (z k)
  have hT (z : Index n) (b : Fin 3) : Mode hs d (T z b) := hm _
  refine (column_sum hμ hs hT s hχ.compact (turnLp hμ i j t F)
    (turnLp hμ i j t G) hw c).symm.trans ?_
  refine column_turn hμ hs (hT v) (fun b => mode_sum hs (fun z => hT z b) c)
    hχ s F G hw t (i := i) (j := j) ?_
  intro a
  exact (hJ i j hij t _).trans (rotate_cons i j t J a v)

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
