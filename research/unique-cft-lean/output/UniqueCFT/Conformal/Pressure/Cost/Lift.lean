module

public import UniqueCFT.Conformal.Pressure.Cost.Limit

/-! An imaginary-time energy is the sum of the energies of the physical
components. This includes vectors of infinite energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter
open scoped Topology ENNReal InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)} {n : ℕ}

def copyFlow (n : ℕ) (U : Flow (Motion H)) : Flow (Motion (Aux n H)) where
  atTime t := copyMotion n (U t)
  add s t := by rw [U.add]; rfl

theorem loss_copy (A : TubeAxis H) (x : Aux n H) (u : ℝ) :
    loss (copyAxis n A) x u = ∑ i, loss A (x i) u := by
  simp only [loss, PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Complex.re_sum,
    Finset.sum_sub_distrib]
  rfl

variable (h : ∀ t : ℝ, ∀ x, A.act t x = U t x)
include h

theorem copyAxis_real (n : ℕ) (t : ℝ) (x : Aux n H) :
    (copyAxis n A).act t x = copyFlow n U t x :=
  PiLp.ext fun i => h t (x i)

theorem rate_copy (x : Aux n H) {u : ℝ} (hu : 0 < u) :
    rate (copyAxis n A) x u = ∑ i, rate A (x i) u := by
  simp only [rate, loss_copy, Finset.sum_div]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    div_nonneg (loss_nonneg h (x i) hu.le) hu.le)]

theorem cost_copy (x : Aux n H) :
    cost (copyAxis n A) x = ∑ i, cost A (x i) := by
  apply tendsto_nhds_unique (rate_tendsto (copyAxis_real h n) x)
  refine (tendsto_finsetSum Finset.univ fun i _ => rate_tendsto h (x i)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (rate_copy h x hu).symm

theorem cost_lift (x : Carrier n H) :
    cost (liftAxis n A) x = ∑ i, ∑ j, cost A (x i j) := by
  rw [liftAxis, cost_copy (copyAxis_real h n)]
  exact Finset.sum_congr rfl fun i _ => cost_copy h (x i)

end UniqueCFT.Entropy.Pressure
end
