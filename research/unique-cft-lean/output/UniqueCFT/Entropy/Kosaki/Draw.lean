module

public import UniqueCFT.Entropy.Kosaki.Physical
public import UniqueCFT.Entropy.Transfer.Draw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Realize the counting-measure fiber space on a common draw of the
two marginal samples. Dividing by the vacuum amplitude is an isometry.
The nonvanishing condition is needed only on the chosen finite alphabet. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open MeasureTheory Transfer
open scoped RealInnerProductSpace

variable {Ω A B W U : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [Fintype A] [Fintype B] [Fintype W] [Fintype U] {T : A → B → ℝ}
    {v : FiberSpace W U}

/-- Reindexing the two sampled records as exterior and interior variables,
with their probability mass read from the vacuum. -/
structure VacuumChart (T : A → B → ℝ) (v : FiberSpace W U) where
  e : (W × U) ≃ (A × B)
  nonzero : ∀ w u, v w u ≠ 0
  mass : ∀ w u, row T (e (w, u)).1 * col T (e (w, u)).2 = (v w u) ^ 2

namespace VacuumChart

variable (C : VacuumChart T v) (D : Draw μ T)

def read (z : FiberSpace W U) (a : A) (b : B) : ℝ :=
  let wu := C.e.symm (a, b)
  z wu.1 wu.2 / v wu.1 wu.2

theorem norm_lift (z : FiberSpace W U) :
    ‖D.lift (C.read z)‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    L2.inner_def, PiLp.norm_sq_eq_of_L2]
  calc
    _ = ∫ ω, C.read z (D.left ω) (D.right ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [D.lift_ae (C.read z)] with ω hω
      rw [hω, Real.inner_apply, sq]
    _ = ∑ p : A × B, row T p.1 * col T p.2 * C.read z p.1 p.2 ^ 2 := by
      rw [D.integral (fun a b => C.read z a b ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      ring
    _ = _ := by
      rw [← C.e.sum_comp (fun p => row T p.1 * col T p.2 * C.read z p.1 p.2 ^ 2),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [C.mass, read]
      simp only [Prod.mk.eta, Equiv.symm_apply_apply]
      have hn := C.nonzero w u
      field_simp

/-- The observation isometry on an arbitrary common probability coupling. -/
def observation : FiberSpace W U →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun z := D.lift (C.read z)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [D.lift_ae (C.read (x + y)), D.lift_ae (C.read x), D.lift_ae (C.read y),
      Lp.coeFn_add (D.lift (C.read x)) (D.lift (C.read y))] with ω h h₁ h₂ hh
    simp only [h, hh, Pi.add_apply, h₁, h₂, read, PiLp.add_apply, add_div]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [D.lift_ae (C.read (c • x)), D.lift_ae (C.read x),
      Lp.coeFn_smul c (D.lift (C.read x))] with ω h h₁ hh
    simp only [h, RingHom.id_apply, hh, Pi.smul_apply, h₁, read, PiLp.smul_apply,
      smul_eq_mul, mul_div_assoc]
  norm_map' := C.norm_lift D

theorem observation_ae (z : FiberSpace W U) :
    C.observation D z =ᵐ[μ] fun ω => C.read z (D.left ω) (D.right ω) :=
  D.lift_ae _

theorem observation_vacuum :
    C.observation D v =ᵐ[μ] fun _ => (1 : ℝ) := by
  filter_upwards [C.observation_ae D v] with ω h
  rw [h]
  exact div_self (C.nonzero _ _)

end VacuumChart
end UniqueCFT.Entropy.Kosaki
end
