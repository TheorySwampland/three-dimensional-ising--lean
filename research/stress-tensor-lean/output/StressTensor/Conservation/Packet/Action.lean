module

public import StressTensor.Conservation.Packet.Word
import StressTensor.Conservation.Isolate.Translate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Pair the displaced stress sum with a fixed word. Its derivative is
the first-slot divergence. For a second one-stress word the TT identity
makes this derivative vanish, even away from the initial second point. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Packet

open Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom (timeReflection)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : MixedKernel} {x : Point 2}

private theorem slide_derivative (x : Point 2) (d : Fin 3) :
    HasDerivAt (slide x d) (Pi.single d 1) 0 := by
  unfold slide
  simpa only [one_smul] using!
    ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single d 1 : Point 2)).const_add x

private theorem head_separated (hx : x 0 < 0) (w : PositiveWord) :
    IsSeparated (Fin.cons x w.x) w.y := by
  refine head_separated_iff.mpr ⟨w.separated, ?_, ?_⟩
  · intro i he
    exact (lt_trans hx (w.stressTime i)).ne (congrFun he 0).symm
  · intro j he
    exact (lt_trans hx (w.magneticTime j)).ne (congrFun he 0).symm

theorem action_deriv (hs : IsSmoothOffDiagonal K) (hx : x 0 < 0) (b : Fin 3)
    (w : PositiveWord) :
    HasDerivAt (fun t => action K (moving x hx b t) w)
      (headDivergence K x w.x w.y w.polarization b) 0 := by
  unfold action headDivergence
  refine HasDerivAt.fun_sum fun d _ => ?_
  have hd := head_diff hs (head_separated hx w) w.polarization (Matrix.single d b 1)
  have hd' := hd.hasFDerivAt
  rw [← slide_zero x d] at hd'
  have hpath := hd'.comp_hasDerivAt 0 (slide_derivative x d)
  rw [slide_zero] at hpath
  refine hpath.congr_of_eventuallyEq ?_
  filter_upwards [slide_negative hx d] with t ht
  rw [moving_eq hx b d ht, singleton_pair]
  rfl

theorem action_slope (hs : IsSmoothOffDiagonal K) (hx : x 0 < 0) (b : Fin 3)
    (w : PositiveWord) :
    Tendsto (fun t => (action K (moving x hx b t) w - action K (moving x hx b 0) w) / t)
      (𝓝[>] 0) (𝓝 (headDivergence K x w.x w.y w.polarization b)) := by
  simpa only [zero_add, smul_eq_mul, div_eq_inv_mul] using
    (action_deriv hs hx b w).tendsto_slope_zero_right

private theorem single_deriv (hs : IsSmoothOffDiagonal K) (ht : IsTTTransverse K)
    (hx : x 0 < 0) (b : Fin 3) {y : Point 2} (hy : y 0 < 0) (A : Tensor) :
    HasDerivAt (fun t => action K (moving x hx b t) (singleton y hy A)) 0 0 := by
  have hne : x ≠ timeReflection 2 y := by
    intro he
    have he' := congrFun he 0
    simp only [timeReflection, ite_true] at he'
    exact (lt_trans hx (neg_pos.mpr hy)).ne he'
  have hd : headDivergence K x (singleton y hy A).x (singleton y hy A).y
      (singleton y hy A).polarization b = 0 :=
    ht x (timeReflection 2 y) hne (mirror A) b
  exact hd ▸ action_deriv hs hx b (singleton y hy A)

/-- Fixing the second step, the first derivative vanishes by TT. -/
theorem gram_deriv (hs : IsSmoothOffDiagonal K) (ht : IsTTTransverse K)
    (hx : x 0 < 0) (b : Fin 3) (s : ℝ) :
    HasDerivAt (fun t => gramSum K (moving x hx b t) (moving x hx b s)) 0 0 := by
  have h (e : Fin 3) :
      HasDerivAt (fun t => action K (moving x hx b t) (moving x hx b s e)) 0 0 := by
    unfold moving
    split <;> exact single_deriv hs ht hx b _ _
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const_zero] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact Finset.sum_comm

end StressTensor.Conservation.Packet
end
