module

public import StressTensor.Affine.Norm.Spread.Basic
public import UniqueCFT.Observation.Collision.Label
public import UniqueCFT.Observation.Collision.Geometry
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Positivity

/-! Product labels are almost surely separated, although their images
under the rounding map may have repetitions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Spread.Data

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation.Collision (locations Separated)
open scoped Topology

variable {ν : CriticalState} {D : Finset Site} {b : Site → ℝ} {s : ℕ} {o : Site}
    {l Q : ℝ} (m : Data ν D b s o l Q)

theorem support : ∀ᵐ x ∂m.μ, (latticeRadius (site D s x - o) : ℝ) ≤ l*s := by
  have h (i : Site) : ∀ᵐ x ∂m.μ,
      site D s x = i → (latticeRadius (i - o) : ℝ) ≤ l*s := by
    by_cases hi : (latticeRadius (i-o) : ℝ) ≤ l*s
    · exact .of_forall fun _ _ => hi
    have hn : m.μ {x | site D s x = i} = 0 :=
      (measureReal_eq_zero_iff).mp (by rw [m.mass]; simp [hi])
    filter_upwards [compl_mem_ae_iff.mpr hn] with x hx he
    exact (hx he).elim
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact hx (site D s x) rfl

theorem noAtoms : NullSingletonClass m.μ := by
  constructor
  intro x
  have ht : Tendsto (fun r : ℝ => (Q*r^(3/2 : ℝ))^2) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => (Q*r^(3/2 : ℝ))^2) := by fun_prop (disch := norm_num)
    simpa only [Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0), mul_zero, zero_pow (by decide : 2 ≠ 0)]
      using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply (measureReal_eq_zero_iff).mp
  refine le_antisymm (ge_of_tendsto ht ?_) measureReal_nonneg
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (measureReal_mono (Set.singleton_subset_iff.mpr
    (Metric.mem_closedBall_self (le_of_lt hr)))).trans (m.ball x r hr)

theorem distinct (n : ℕ) (i j : Fin n) (hij : j ≠ i) :
    ∀ᵐ x ∂locations m.μ n, x j ≠ x i := by
  let : NullSingletonClass m.μ := m.noAtoms
  let a : {k : Fin n // k = i} := ⟨i, rfl⟩
  let b' : {k : Fin n // ¬ k = i} := ⟨j, hij⟩
  refine (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n => m.μ)
    (fun k => k = i)).quasiMeasurePreserving.ae (p := fun z => z.2 b' ≠ z.1 a) ?_
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr (.of_forall fun x => ?_)
  · exact (measurableSet_eq_fun ((measurable_pi_apply b').comp measurable_snd)
      ((measurable_pi_apply a).comp measurable_fst)).compl
  · exact Measure.ae_eval_ne (fun _ => m.μ) b' (x a)

theorem separated (n : ℕ) : ∀ᵐ x ∂locations m.μ n,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Separated ε x := by
  have hh : ∀ᵐ x ∂locations m.μ n, ∀ i j, j ≠ i → x j ≠ x i := by
    simp only [ae_all_iff]
    exact m.distinct n
  filter_upwards [hh] with x hx
  simp only [Separated, eventually_all]
  intro i j hij
  exact (eventually_lt_nhds (dist_pos.mpr (hx i j hij).symm)).filter_mono
    nhdsWithin_le_nhds |>.mono fun _ h => h.le

end StressTensor.Affine.Spread.Data
end
