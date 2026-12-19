module

public import StressTensor.IsingIII.EvenPair.Proxy.Finite
import Mathlib.Tactic.Positivity

/-! A thermodynamic representative for a matrix on two patches. The
diameter parameter controls truncation only. The bound on the reading
itself comes from the two fixed-ratio shell comparisons. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Proxy

open Filter MeasureTheory UniqueCFT UniqueCFT.Entropy UniqueCFT.Mixing
open UniqueCFT.Record UniqueCFT.Transfer
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Topology Matrix.Norms.L2Operator

theorem critical_pair (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (q : Narrow.Power) {a s D : ℝ}, 0 < a → a ≤ s → 0 < D → 3 * (q.b : ℝ) * s ≤ D →
      ∀ (o p : PlaneSite) (R : ℕ), b ≤ R →
      ∀ (U V : Finset PlaneSite), U ⊆ V →
      (∀ i ∈ U, latticeRadius (planeEmbed i - planeEmbed o) ≤ R ∨
        latticeRadius (planeEmbed i - planeEmbed p) ≤ R) →
      (∀ i ∈ U, ∀ j ∈ U, a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) ≤ 3 * s) →
      (∀ i ∈ U, ∀ j : PlaneSite, j ∉ V →
        D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) →
      ∀ B : Matrix (Pattern U) (Pattern U) ℝ,
      ProxyFor ν (nearCube o R ∪ nearCube p R)
        (fun i => upperOutside o R i ∧ upperOutside p R i)
        (spinAction (planeLaw ν) (V \ U) B) (C * ‖B‖)
        (2 * (q.C * (3 * s / D) ^ q.α) * ‖B‖) := by
  obtain ⟨b, C, hb, hc, h⟩ := Cut.exists_bound ν
  refine ⟨b, C ^ 2, hb, one_le_pow₀ hc, ?_⟩
  intro q a s D ha has hd hsmall o p R hR U V huv hu hs ht B
  refine limit_proxy ν (spinAction_local _ _ B)
    (fun n => spinAction_local (planeBoxLaw n) (V \ U) B)
    (spinAction_tendsto ν Finset.disjoint_sdiff B) ?_
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop V)] with n hn
  let P : Cut n U := ⟨huv.trans hn, o, p, R, hb.trans hR, hu⟩
  obtain ⟨W, hw, bw, hp⟩ := finite_pair P (h P hR) B
  refine ⟨W, hw, bw, ?_⟩
  intro T hT G lg bg
  have he : V \ U ⊆ planeBox n \ U :=
    Finset.sdiff_subset_sdiff hn (Finset.Subset.refl U)
  have ht' (i) (hi : i ∈ U) (j) (hj : j ∈ (planeBox n \ U) \ (V \ U)) :
      D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
    apply ht i hi j
    intro hjv
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_sdiff.mpr
      ⟨hjv, (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).2⟩)
  have he' := square_physical B q ha has hd hsmall (huv.trans hn) he hs ht'
  rw [abs_sub_comm, ← hp T hT G lg, freeAverage, freeAverage, ← DSS.average_sub]
  simp only [← sub_mul, action_extend]
  have hC := q.hC
  have hs' := ha.trans_le has
  exact average_pair_le (boxJ n) 0 _ (fun σ => G (extendSpin (box n) σ))
    (fun σ => bg _) (by positivity) he'

end StressTensor.IsingIII.EvenPair.Proxy
end
