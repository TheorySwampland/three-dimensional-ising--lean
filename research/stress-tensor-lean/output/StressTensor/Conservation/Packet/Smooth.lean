module

public import StressTensor.Conservation.Packet.Action
public import StressTensor.Conservation.Packet.Rectangle

/-! The two stress displacements are independent variables. The reflected
pair stays off the coincidence diagonal on a neighborhood of zero, where
the moving-word Gram sum is C². -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Packet

open Filter QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom (timeReflection)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : MixedKernel} {x : Point 2}

private def positions (x : Point 2) (d e : Fin 3) (p : ℝ × ℝ) :
    Config 2 2 × Config 2 0 :=
  (![slide x d p.1, timeReflection 2 (slide x e p.2)], Fin.elim0)

private theorem positions_smooth (x : Point 2) (d e : Fin 3) :
    ContDiff ℝ 2 (positions x d e) := by
  unfold positions
  refine ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) contDiff_const
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, slide]
    fun_prop
  · simp only [Fin.mk_one, Matrix.cons_val_one]
    refine contDiff_pi.mpr fun j => ?_
    by_cases hj : j = 0 <;> simp [timeReflection, hj, slide] <;> fun_prop

private theorem positions_separated {d e : Fin 3} {p : ℝ × ℝ}
    (hu : slide x d p.1 0 < 0) (hv : slide x e p.2 0 < 0) :
    IsSeparated (positions x d e p).1 (positions x d e p).2 := by
  have ne : slide x d p.1 ≠ timeReflection 2 (slide x e p.2) := by
    intro he
    have h := congrFun he 0
    simp only [timeReflection, ite_true] at h
    exact (lt_trans hu (neg_pos.mpr hv)).ne h
  refine separated_iff.mpr ⟨?_, Function.injective_of_subsingleton _, fun _ j => Fin.elim0 j⟩
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [positions]

private theorem pairing_smooth (hs : IsSmoothOffDiagonal K) (hx : x 0 < 0) (b d e : Fin 3) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
      reflectedPairing K (moving x hx b p.1 d) (moving x hx b p.2 e)) (0, 0) := by
  let P := positions x d e
  let A : Fin 2 → Tensor := ![Matrix.single d b 1, mirror (Matrix.single e b 1)]
  let U : Set (ℝ × ℝ) := {p | slide x d p.1 0 < 0 ∧ slide x e p.2 0 < 0}
  have hU : U ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
    ((continuous_fst.tendsto ((0 : ℝ), (0 : ℝ))).eventually (slide_negative hx d)).and
      ((continuous_snd.tendsto ((0 : ℝ), (0 : ℝ))).eventually (slide_negative hx e))
  have hc : ContDiffOn ℝ 2 (fun p => K 2 0 (P p).1 (P p).2 A) U :=
    ((hs 2 0 A).of_le (by simp)).comp (positions_smooth x d e).contDiffOn
      (fun _ hp => positions_separated hp.1 hp.2)
  refine (hc.contDiffAt hU).congr_of_eventuallyEq ?_
  filter_upwards [hU] with p hp
  rw [moving_eq hx b d hp.1, moving_eq hx b e hp.2, singleton_pair]
  rfl

/-- The second difference of the packet norm is a mixed difference,
not a second derivative of the diagonal restriction alone. -/
theorem gram_limit (hs : IsSmoothOffDiagonal K) (ht : IsTTTransverse K)
    (hx : x 0 < 0) (b : Fin 3) :
    let u := moving x hx b
    Tendsto (fun t => (gramSum K (u t) (u t) - gramSum K (u 0) (u t) -
      (gramSum K (u t) (u 0) - gramSum K (u 0) (u 0))) / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  let u := moving x hx b
  have hc : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => gramSum K (u p.1) (u p.2)) (0, 0) :=
    ContDiffAt.sum fun d _ => ContDiffAt.sum fun e _ => pairing_smooth hs hx b d e
  exact rectangle_limit hc (Eventually.of_forall (gram_deriv hs ht hx b))

end StressTensor.Conservation.Packet
end
