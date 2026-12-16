module

public import UniqueCFT.Model.Report.Null.CoarseEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical reverse law defines a real linear endomorphism
of the space of rapidly localized table observables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Filter Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {u : Space P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hi : u ∈ D.inputs) {f : (Site → P.menu.A) → ℝ}

include hi in
theorem reverse_localized (hf : f ∈ localized P.menu.A) : D.reverse u f ∈ localized P.menu.A := by
  have hf' := localized_continuous hf
  apply localized_iff.mpr
  intro q
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((far_budget q).and (eventually_ge_atTop 60))
  obtain ⟨B,hB,hb,hv⟩ := localized_iff.mp hf q
  let C := B+1
  have hc : 0 < C := by unfold C; positivity
  have hbc : B ≤ C := le_add_of_nonneg_right zero_le_one
  let K := max B (max ((1+(M:ℝ))^q*(B+B)) (2*(10^q*C+3*C)))
  have hK : B ≤ K := le_max_left _ _
  have hu (x : Site → P.menu.A) := Step.full_bound hi hf' hb x
  refine ⟨K,hB.trans hK,fun x => (hu x).trans hK,fun m x y hxy => ?_⟩
  rcases le_total m M with hm|hm
  · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (add_le_add_right (Nat.cast_le.mpr hm) _) _)
      ((abs_sub _ _).trans (add_le_add (hu x) (hu y))) (abs_nonneg _) (by positivity)
  obtain ⟨h₁,h₂⟩ := hM m hm
  have hh := reverse_near hi hf' q hc (fun z => (hb z).trans hbc)
    (fun l x y h => (hv l x y h).trans hbc) (m := m) (by omega) (h₁ _ (by omega))
  have hy := hh y
  have he := expect_reads D m u (f ∘ cut a (m/10)) x y hxy
  dsimp only at he
  rw [← he,dist_comm] at hy
  rw [← Real.dist_eq]
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (D.reverse u f x)
    (D.expect m x u (f ∘ cut a (m/10))) (D.reverse u f y)) (by positivity : 0 ≤ (1+(m:ℝ))^q)
  rw [mul_add] at ht
  rw [two_mul]
  exact ht.trans (add_le_add (hh x) hy)

def coarse : Module.End ℝ ↥(localized P.menu.A) where
  toFun f := ⟨D.reverse u f.val,reverse_localized hi f.property⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    have h := (Step.expect_full hi (localized_continuous f.property) x).add
      (Step.expect_full hi (localized_continuous g.property) x)
    exact tendsto_nhds_unique_of_eventuallyEq
      (Step.expect_full hi (localized_continuous (f+g).property) x) h
      (.of_forall fun _ => Law.mean_add _ _ _)
  map_smul' b f := by
    apply Subtype.ext
    funext x
    exact tendsto_nhds_unique_of_eventuallyEq
      (Step.expect_full hi (localized_continuous (b • f).property) x)
      ((Step.expect_full hi (localized_continuous f.property) x).const_mul b)
      (.of_forall fun _ => Law.mean_const_mul _ _ _)

theorem coarse_apply (f : ↥(localized P.menu.A)) :
    (coarse hi f).val = D.reverse u f.val := rfl

end UniqueCFT.Report.Null
end
