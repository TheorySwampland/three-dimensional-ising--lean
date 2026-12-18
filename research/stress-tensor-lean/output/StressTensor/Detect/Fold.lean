module

public import StressTensor.Cone.Test
import StressTensor.Orbit.Basic
import Mathlib.Tactic.Ring

/-! Detecting a magnetic vector by folded colors. The inverse of the
four-channel matrix has coefficients ±1. A common free coordinate
keeps all folded magnetic probes separated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Separation
open UniqueCFT.Radial (Ambient)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {n : ℕ}

/-- Exact inverse of the signed folding convention, including the
minus sign in the fourth channel. -/
theorem unfold_reading (g : Fin 4) (f : RealTest) (ω : TemperedField) :
    ∑ c, 4 * weight c g * reading c f ω = ω (image g f) := by
  fin_cases g <;> norm_num [Fin.sum_univ_succ, reading_eq, Route.channel, weight] <;> ring

theorem unfold_product (g : Fin n → Fin 4) (f : Fin n → RealTest) (ω : TemperedField) :
    ∏ i, ω (image (g i) (f i)) =
      ∑ c : Fin n → Fin 4, (∏ i, 4 * weight (c i) (g i)) * word c f ω := by
  simp_rw [← unfold_reading]
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Fin 4)]
  simp only [Finset.prod_mul_distrib, word]

theorem unfold_pairing (hμ : IsSubsequentialScalingLimit ν p a μ)
    (x : Ambient μ) (g : Fin n → Fin 4) (f : Fin n → RealTest) :
    (∫ ω, x ω * ∏ i, ω (image (g i) (f i)) ∂μ.toMeasure) =
      ∑ c : Fin n → Fin 4, (∏ i, 4 * weight (c i) (g i)) *
        ∫ ω, x ω * word c f ω ∂μ.toMeasure := by
  simp_rw [unfold_product g f, Finset.mul_sum, mul_left_comm (x _)]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun c _ => ((Lp.memLp x).integrable_mul (word_memLp hμ c f)).const_mul _

theorem act_third (g : Fin 4) (x : Point 2) : act g x 2 = x 2 := by
  norm_num [act]

theorem act_radius (g : Fin 4) (x : Point 2) : radius (act g x) = radius x := by
  unfold radius
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [← sq_abs, act_abs, sq_abs]

theorem image_tsupport (g : Fin 4) (f : RealTest) :
    tsupport ⇑(image g f) ⊆ act g ⁻¹' tsupport ⇑f := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage (Orbit.continuous_act g))
  intro x hx
  exact subset_tsupport _ (show f (act g x) ≠ 0 by rw [← image_apply]; exact hx)

end StressTensor.Cone

namespace StressTensor.Detect

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Cone StressTensor.Separation
open UniqueCFT.Radial (Ambient)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U : Set (Point 2)} {n : ℕ}

/-- A positive window supported in a single one of the four chambers. -/
structure Piece (U : Set (Point 2)) (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  nonneg : ∀ x, 0 ≤ f x
  region : tsupport ⇑f ⊆ U
  side : ∃ g, ∀ x ∈ tsupport ⇑f, Chamber (act g x)

def Separate (f : Fin n → RealTest) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ tsupport ⇑(f i), ∀ y ∈ tsupport ⇑(f j), x 2 ≠ y 2

def Detected (x : Ambient μ) (U : Set (Point 2)) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Fin 4) (f : Fin n → RealTest),
    (∀ i, Probe (f i)) ∧ (∀ i, tsupport ⇑(f i) ⊆ U) ∧
    (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) ∧
    (∫ ω, x ω * word c f ω ∂μ.toMeasure) ≠ 0

/-- Reflect the original pieces into the positive chamber and expand
one row of the inverse matrix per point. -/
theorem of_pieces (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hU : ∀ g x, act g x ∈ U → x ∈ U)
    {x : Ambient μ} {f : Fin n → RealTest} (hf : ∀ i, Piece U (f i))
    (hs : Separate f) (hn : (∫ ω, x ω * ∏ i, ω (f i) ∂μ.toMeasure) ≠ 0) :
    Detected x U := by
  choose g hg using fun i => (hf i).side
  let F (i : Fin n) := image (g i) (f i)
  have hp (i) : Probe (F i) := by
    refine ⟨image_compact _ (hf i).compact, ?_, ?_⟩
    · intro w
      unfold F; rw [image_apply]
      exact (hf i).nonneg _
    · intro w hw
      have hu := hg i _ (image_tsupport _ _ hw)
      rwa [act_twice] at hu
  have hu (i) : tsupport ⇑(F i) ⊆ U :=
    fun w hw => hU (g i) w ((hf i).region (image_tsupport _ _ hw))
  have hd (i j : Fin n) (hij : i ≠ j) : Disjoint (tsupport ⇑(F i)) (tsupport ⇑(F j)) := by
    rw [Set.disjoint_left]
    intro w hi hj
    exact hs i j hij _ (image_tsupport _ _ hi) _ (image_tsupport _ _ hj)
      ((act_third (g i) w).trans (act_third (g j) w).symm)
  by_contra he
  apply hn
  have heq := unfold_pairing hμ x g F
  have hI (i) : image (g i) (F i) = f i := by unfold F; rw [image_op, op_self, image_zero]
  simp only [hI] at heq
  rw [heq]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [show (∫ ω, x ω * word c F ω ∂μ.toMeasure) = 0 from
    by_contra fun h => he ⟨n,c,F,hp,hu,hd,h⟩, mul_zero]

end StressTensor.Detect
end
