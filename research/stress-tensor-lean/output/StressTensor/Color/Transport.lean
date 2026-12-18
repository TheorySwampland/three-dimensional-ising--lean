module

public import StressTensor.Cone.Test
public import NonzeroQFT.HankelPacket
import UniqueCFT.Field.Coupling.RigidLaw
import UniqueCFT.Field.ReflectionCluster
import Mathlib.Tactic.Abel

/-! Translate the fixed test configuration far into the chamber. Its four
reflected copies separate in physical space, while all within-copy
moments are exactly preserved by the actual magnetic field law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Cone StressTensor.Separation
open UniqueCFT.Coupling UniqueCFT.Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {n : ℕ}

/-- Direction strictly transverse to both reflecting planes. -/
def diagonal : Point 2 := ![1, 1, 0]

def moved (t : ℝ) (f : RealTest) : RealTest := shiftProbe (t • diagonal) f

def copy (g : Fin 4) (t : ℝ) (f : RealTest) : RealTest := image g (moved t f)

theorem copy_nonneg (g : Fin 4) (t : ℝ) {f : RealTest} (h : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ copy g t f x := by
  intro x
  rw [copy, image_apply, moved, shiftProbe_apply]
  exact h _

theorem image_moment (hμ : IsSubsequentialScalingLimit ν p a μ) (g : Fin 4)
    (f : Fin n → RealTest) :
    mixedMoment μ (fun i => image g (f i)) = mixedMoment μ f := by
  fin_cases g
  · rfl
  · exact (mirror (axis 0)).mixed_pull hμ f
  · exact (mirror (axis 1)).mixed_pull hμ f
  · exact ((mirror (axis 0)).mixed_pull hμ (fun i => (mirror (axis 1)).pull (f i))).trans
      ((mirror (axis 1)).mixed_pull hμ f)

theorem shift_moment (hμ : IsSubsequentialScalingLimit ν p a μ) (u : Point 2)
    (f : Fin n → RealTest) :
    mixedMoment μ (fun i => shiftProbe u (f i)) = mixedMoment μ f := by
  let r : Rigid := ⟨1, by simp, -u⟩
  have he (g : RealTest) : shiftProbe u g = r.pull g := by
    ext x
    rw [shiftProbe_apply, Rigid.pull_apply, Rigid.motion_apply]
    simp only [r, Matrix.one_mulVec, sub_eq_add_neg]
  simp_rw [he]
  exact r.mixed_pull hμ f

theorem copy_moment (hμ : IsSubsequentialScalingLimit ν p a μ) (g : Fin 4)
    (t : ℝ) (f : Fin n → RealTest) :
    mixedMoment μ (fun i => copy g t (f i)) = mixedMoment μ f :=
  (image_moment hμ g (fun i => moved t (f i))).trans (shift_moment hμ _ f)

theorem copy_pair (hμ : IsSubsequentialScalingLimit ν p a μ)
    (g : Fin 4) (t : ℝ) (f h : RealTest) :
    mixedMoment μ ![copy g t f, copy g t h] = mixedMoment μ ![f,h] := by
  refine Eq.trans (congrArg (mixedMoment μ) ?_) (copy_moment hμ g t ![f,h])
  funext i
  fin_cases i <;> rfl

theorem copy_translate (g : Fin 4) (t : ℝ) (f : RealTest) :
    copy g t f = shiftProbe (t • act g diagonal) (image g f) := by
  ext x
  rw [copy, image_apply, moved, shiftProbe_apply, shiftProbe_apply, image_apply]
  apply congrArg f
  have hs (y : Point 2) : act g (x - y) = act g x - act g y := by
    ext i
    simp only [act, Pi.sub_apply]
    split <;> ring
  rw [hs, act_smul, act_twice]

theorem translated_pair (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f h : RealTest) (x y : Point 2) :
    mixedMoment μ ![shiftProbe x f, shiftProbe y h] =
      mixedMoment μ ![f, shiftProbe (y-x) h] := by
  refine Eq.trans (congrArg (mixedMoment μ) ?_)
    (shift_moment hμ x ![f, shiftProbe (y-x) h])
  funext i
  fin_cases i
  · rfl
  · change shiftProbe y h = shiftProbe x (shiftProbe (y-x) h)
    ext u
    simp only [shiftProbe_apply]
    congr 1
    abel

theorem direction_injective : Function.Injective (fun g => act g diagonal) := by
  intro g h e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  fin_cases g <;> fin_cases h <;> first | rfl | solve | norm_num [act, diagonal] at e0 | norm_num [act, diagonal] at e1

theorem drift {g h : Fin 4} (hgh : g ≠ h) :
    Tendsto (fun t : ℝ => t • act h diagonal - t • act g diagonal)
      atTop (cocompact (Point 2)) := by
  have hv : 0 < ‖act h diagonal - act g diagonal‖ :=
    norm_sub_pos_iff.mpr (direction_injective.ne hgh.symm)
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  refine (tendsto_id.atTop_mul_const hv).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht]
  rfl

/-- Exact diagonal pairings and decaying cross pairings. -/
theorem pair_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (g h : Fin 4) (f k : RealTest) :
    Tendsto (fun t : ℝ => mixedMoment μ ![copy g t f, copy h t k]) atTop
      (𝓝 (if g = h then mixedMoment μ ![f,k] else 0)) := by
  by_cases e : g = h
  · subst h
    simp only [copy_pair hμ, ite_true, tendsto_const_nhds]
  rw [ite_eq_right e]
  refine ((UniqueCFT.tendsto_translated_pair_zero hμ (image g f) (image h k)).comp
    (drift e)).congr fun t => ?_
  simp only [copy_translate, translated_pair hμ, Function.comp_apply]

end StressTensor.Color
end
