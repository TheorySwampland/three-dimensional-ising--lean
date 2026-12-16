module

public import UniqueCFT.Conformal.Domain.GraphLinear
public import UniqueCFT.Conformal.Domain.Split
public import UniqueCFT.Conformal.Domain.Series

/-! The cut-off modular generator is a complex continuous linear map.
Its successive differences can grow at most like 256^n in the upper
half-plane, but decay like 4^(-n) on each bounded interval of real
translations of a smoothed local vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : ModularAction E} {P : Resolution M}
variable (Q : Split P) (L : ComplexAction M)

include Q in
theorem low_complex (n : ℕ) (a : ℂ) (x : E) :
    P.low n (a • x) = a • P.low n x := by
  have h : P.high n (a • x) = a • P.high n x := by rw [Q.high_eq, Q.high_eq, map_smul,
    map_smul, smul_add]
  rw [Resolution.high_apply, Resolution.high_apply, smul_sub] at h
  exact sub_right_inj.mp h

/-- Bounded linear approximations to the modular generator. -/
def cutoff (Q : Split P) (L : ComplexAction M) (n : ℕ) : E →L[ℂ] E :=
  LinearMap.mkContinuous ({
    toFun := fun x => M.J (P.low n x)
    map_add' := by
      intro x y
      apply P.generator
      simp only [map_add]
      exact HasDerivAt.fun_add (P.smooth n x) (P.smooth n y)
    map_smul' := by
      intro a x
      apply P.generator
      simp only [low_complex Q, L.linear, RingHom.id_apply]
      exact HasDerivAt.const_smul a (P.smooth n x) } : E →ₗ[ℂ] E)
    (16^n) (P.bound n)

@[simp] theorem cutoff_apply (n : ℕ) (x : E) :
    cutoff Q L n x = M.J (P.low n x) := rfl

def band (Q : Split P) (L : ComplexAction M) (n : ℕ) : E →L[ℂ] E :=
  cutoff Q L (2 * (n + 1)) - cutoff Q L (2 * n)

theorem norm_band (n : ℕ) (x : E) :
    ‖band Q L n x‖ ≤ 257 * 256^n * ‖x‖ := by
  simp only [band, sub_apply, cutoff_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (P.bound _ _) (P.bound _ _)).trans_eq ?_)
  rw [pow_mul, pow_mul, pow_succ, show (16 : ℝ)^2 = 256 by norm_num]
  ring

variable [CompleteSpace E]

theorem norm_band_tail {A : ℝ} {x : E} (hx : P.Tail A x) (n : ℕ) :
    ‖band Q L n x‖ ≤ 40 * A * (1/4 : ℝ)^n := by
  simp only [band, sub_apply, cutoff_apply]
  rw [← dist_eq_norm]
  refine (dist_triangle _ (M.J x) _).trans ?_
  rw [dist_comm (M.J x)]
  refine (add_le_add (hx.graph.2 _) (hx.graph.2 _)).trans_eq ?_
  rw [pow_mul, pow_mul, pow_succ, show (1/2 : ℝ)^2 = 1/4 by norm_num]
  ring

/-- No assumption on the high-frequency tails at non-real points is
made. Local estimates on the real axis suffice. -/
theorem band_series {F : ℂ → E} {B : ℝ} (hb : 0 ≤ B) (hf : UpperBound F B)
    (ht : ∀ R : ℝ, 0 < R → ∃ A : ℝ, ∀ t ∈ Ioo (-R) R, P.Tail A (F t)) :
    GeometricSeries (fun n z => band Q L n (F z)) := by
  constructor
  · refine ⟨257 * B, by positivity, fun n => ⟨?_, ?_, ?_⟩⟩
    · exact (band Q L n).differentiable.comp_differentiableOn hf.hol
    · exact (band Q L n).continuous.comp_continuousOn hf.cont
    · intro z hz
      refine (norm_band Q L n (F z)).trans ?_
      rw [mul_right_comm (257 : ℝ) B]
      exact mul_le_mul_of_nonneg_left (hf.bound z hz) (by positivity)
  · intro R hR
    obtain ⟨A, ha⟩ := ht R hR
    exact ⟨40 * A, fun n t h => norm_band_tail Q L (ha t h) n⟩

end UniqueCFT.Diamond.Domain
end
