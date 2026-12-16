module

public import UniqueCFT.Conformal.Domain.WordDifference
public import UniqueCFT.Conformal.Domain.Smooth

/-! Every finite real Wightman word is a smooth vector for all translation
groups. The exact derivative is the sum of words obtained by varying one
test. There is no disjointness restriction on their supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open QFTInfra.Foundation QFTInfra.WightmanAxiom Filter
open Diamond.Domain
open scoped Topology ContDiff

variable {d n : ℕ} [NeZero d] (R : WightmanFamily d)

theorem hasDerivAt_vector_zero (v : Point d) (f : Fin n → Letter d) :
    HasDerivAt (fun t => (timeGroup R v).U t (vector R (List.ofFn f)))
      (∑ i, vector R (List.ofFn (Function.update f i (testDerivative v (f i))))) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, (timeGroup R v).zero, one_apply_eq_self, timeGroup_vector,
    List.map_ofFn, vector_difference]
  exact tendsto_finsetSum _ fun i _ =>
    ((continuous_vector_ofFn R).tendsto _).comp (shifted_letter_tendsto f v i)

theorem hasDerivAt_vector (v : Point d) (f : Fin n → Letter d) (t : ℝ) :
    HasDerivAt (fun s => (timeGroup R v).U s (vector R (List.ofFn f)))
      (∑ i, (timeGroup R v).U t
        (vector R (List.ofFn (Function.update f i (testDerivative v (f i)))))) t := by
  let U := timeGroup R v
  have h := ((U.U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_vector_zero R v f)
  rw [hasDerivAt_iff_tendsto_slope_zero, ← map_sum]
  refine h.tendsto_slope_zero.congr fun s => ?_
  simp only [Function.comp_apply, zero_add, (timeGroup R v).zero, (timeGroup R v).add,
    one_apply_eq_self, ContinuousLinearMap.comp_apply]
  rfl

theorem contDiff_timeGroup_ofFn (v : Point d) (f : Fin n → Letter d) :
    ContDiff ℝ ∞ (fun s => (timeGroup R v).U s (vector R (List.ofFn f))) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing f with
  | zero => exact contDiff_zero.mpr ((timeGroup R v).continuous _)
  | succ k ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_vector R v f t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun s => (timeGroup R v).U s (vector R (List.ofFn f))) =
        fun t => ∑ i, (timeGroup R v).U t
          (vector R (List.ofFn (Function.update f i (testDerivative v (f i))))) from
      funext fun t => (hasDerivAt_vector R v f t).deriv]
    exact ContDiff.sum fun i _ => ih _

/-- Smooth time dependence on actual GNS word vectors, including the vacuum. -/
theorem contDiff_timeGroup_vector (v : Point d) (u : List (Letter d)) :
    ContDiff ℝ ∞ (fun t => (timeGroup R v).U t (vector R u)) := by
  simpa only [List.ofFn_get] using contDiff_timeGroup_ofFn R v u.get

theorem vector_smooth (v : Point d) (u : List (Letter d)) :
    SmoothVector (timeGroup R v) (vector R u) := contDiff_timeGroup_vector R v u

theorem vector_mem_generatorDomain (v : Point d) (u : List (Letter d)) :
    vector R u ∈ (timeGroup R v).generatorDomain := (vector_smooth R v u).mem

/-- On the dense word span the skew generator is exactly the sum of
transposed source derivatives. -/
theorem velocity_vector (v : Point d) (f : Fin n → Letter d) :
    velocity (timeGroup R v) (vector R (List.ofFn f)) =
      ∑ i, vector R (List.ofFn (Function.update f i (testDerivative v (f i)))) :=
  (hasDerivAt_energy _ (vector_mem_generatorDomain R v _)).unique
    (hasDerivAt_vector_zero R v f)

end UniqueCFT.GNS
end
