module

public import UniqueCFT.Lattice.Report.Collar.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A signed conditional expectation under a possibly vanishing remote
weight. The reference measure can include arbitrary common local pins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A B P S T : Finset Site}
    {X Y G F H : SpinConfiguration → ℝ} {ε : ℝ}

variable {p : SpinConfiguration → ℝ}

lemma contrast_pair (lf : SpinLocal T F) (lg : SpinLocal T G) (hf : ∀ σ, |F σ| ≤ G σ)
    (lh : SpinLocal A H) :
    (∫ σ, G σ * (contrast ν T A F G σ * H σ) ∂ν.val.toMeasure) =
      ∫ σ, F σ * H σ ∂ν.val.toMeasure := by
  rw [← recordPrediction_pair ν.val lg ((contrast_local ν T A F G).mul lh),
    ← recordPrediction_pair ν.val lf lh]
  simp only [← mul_assoc, prediction_contrast ν _ _ hf]

def contrastEnergy (T A : Finset Site) (F G p : SpinConfiguration → ℝ) :=
  ∫ σ, G σ * (p σ * contrast ν T A F G σ ^ 2) ∂ν.val.toMeasure

theorem contrast_energy_eq (lf : SpinLocal T F) (lg : SpinLocal T G) (hf : ∀ σ, |F σ| ≤ G σ)
    (lp : SpinLocal A p) :
    contrastEnergy ν T A F G p =
      ∫ σ, F σ * (p σ * contrast ν T A F G σ) ∂ν.val.toMeasure := by
  rw [contrastEnergy, ← contrast_pair ν lf lg hf (lp.mul (contrast_local ν T A F G))]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem contrast_increment (lf : SpinLocal T F) (lg : SpinLocal T G) (hf : ∀ σ, |F σ| ≤ G σ)
    (lp : SpinLocal A p) (hab : A ⊆ B) :
    (∫ σ, G σ * (p σ * (contrast ν T B F G σ - contrast ν T A F G σ)^2)
      ∂ν.val.toMeasure) = contrastEnergy ν T B F G p - contrastEnergy ν T A F G p := by
  let X := contrast ν T B F G
  let Y := contrast ν T A F G
  have lx := contrast_local ν T B F G
  have ly := contrast_local ν T A F G
  have he : (∫ σ, G σ * (X σ * (p σ * Y σ)) ∂ν.val.toMeasure) =
      contrastEnergy ν T A F G p :=
    (contrast_pair ν lf lg hf ((lp.mul ly).mono hab)).trans
      (contrast_energy_eq ν lf lg hf lp).symm
  have hi := (lg.product ((lp.mono hab).mul lx.square)).integrable ν.val
  have hj := ((lg.product (lx.mul ((lp.mul ly).mono hab))).integrable ν.val).const_mul 2
  have hk := (lg.product (lp.mul ly.square)).integrable ν.val
  have hx (σ : SpinConfiguration) :
      G σ * (p σ * (X σ - Y σ)^2) =
        G σ * (p σ * X σ ^ 2) - 2 * (G σ * (X σ * (p σ * Y σ))) + G σ * (p σ * Y σ ^ 2) := by
    ring
  change (∫ σ, G σ * (p σ * (X σ - Y σ)^2) ∂ν.val.toMeasure) = _
  simp_rw [hx]
  have hm : Integrable (fun σ => G σ * (p σ * X σ ^ 2) - 2 * (G σ * (X σ * (p σ * Y σ))))
      ν.val.toMeasure := hi.sub hj
  rw [integral_add hm hk, integral_sub hi hj, integral_const_mul, he]
  change contrastEnergy ν T B F G p - 2 * contrastEnergy ν T A F G p +
    contrastEnergy ν T A F G p = _
  ring

theorem contrast_charge (lf : SpinLocal T F) (lg : SpinLocal T G) (hf : ∀ σ, |F σ| ≤ G σ)
    (lp : SpinLocal A p) (hp : ∀ σ, 0 ≤ p σ)
    (he : 0 ≤ ε) (ho : BoxOdds B T ε) :
    contrastEnergy ν T (A ∪ B) F G p - contrastEnergy ν T A F G p ≤
      (2*ε)^2 * ∫ σ, G σ * p σ ∂ν.val.toMeasure := by
  rw [← contrast_increment ν lf lg hf lp Finset.subset_union_left, ← integral_const_mul]
  have lh := (contrast_local ν T (A ∪ B) F G).sub
    ((contrast_local ν T A F G).mono Finset.subset_union_left)
  refine integral_mono ((lg.product (lp.product lh.square)).integrable ν.val)
    (((lg.product lp).integrable ν.val).const_mul _) fun σ => ?_
  dsimp only
  rw [mul_comm ((2*ε)^2), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((contrast_gap ν A he ho hf σ).trans
      (le_abs_self _))) (hp σ)) ((abs_nonneg _).trans (hf σ))

theorem contrast_chain (lf : SpinLocal T F) (lg : SpinLocal T G) (hf : ∀ σ, |F σ| ≤ G σ)
    (lp : SpinLocal A p) (hp : ∀ σ, 0 ≤ p σ)
    {ι : Type*} (I : Finset ι) (L : ι → Finset Site) (e : ι → ℝ)
    (he : ∀ i ∈ I, 0 ≤ e i) (ho : ∀ i ∈ I, BoxOdds (L i) T (e i)) :
    contrastEnergy ν T (A ∪ I.biUnion L) F G p - contrastEnergy ν T A F G p ≤
      (∑ i ∈ I, (2 * e i)^2) * ∫ σ, G σ * p σ ∂ν.val.toMeasure := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have h₁ := ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
      (fun j hj => ho j (Finset.mem_insert_of_mem hj))
    have h₂ := contrast_charge ν lf lg hf
      (lp.mono (Finset.subset_union_left (s₂ := I.biUnion L))) hp
      (he i (Finset.mem_insert_self _ _)) (ho i (Finset.mem_insert_self _ _))
    rw [Finset.biUnion_insert, Finset.union_comm (L i), ← Finset.union_assoc,
      Finset.sum_insert hi, add_mul]
    linarith only [h₁, h₂]

end UniqueCFT.Report.Collar
end
