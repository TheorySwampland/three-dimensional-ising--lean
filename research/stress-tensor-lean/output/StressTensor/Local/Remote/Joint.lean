module

public import StressTensor.Local.Remote.Difference
public import StressTensor.Local.Remote.Read
public import StressTensor.Local.Join
public import StressTensor.Local.Strong

/-! Wick observations on any sequence of finite Gaussian spaces sharing
an ambient Hilbert space, including spliced true and auxiliary noises. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory
open UniqueCFT.Observation
open StressTensor.Ward (polynomial polynomial_wick powerCost)
open scoped Topology RealInnerProductSpace

variable {m : ℕ} {E : ℕ → Type*} {H : Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : ∀ n, E n →ₗᵢ[ℝ] H) (q : ∀ n, Fin m → E n)
    (hq : ∀ i, ∃ v : H, Tendsto (fun n => U n (q n i)) atTop (𝓝 v))

include hq

omit [∀ n, FiniteDimensional ℝ (E n)] [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)] in
theorem probe_bound : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ∀ i, ‖q n i‖ ≤ B := by
  choose v hv using hq
  let B := (∑ i, ‖v i‖) + 1
  refine ⟨B, by unfold B; positivity, eventually_all.mpr fun i => ?_⟩
  have hi : ‖v i‖ < B := lt_of_le_of_lt
    (Finset.single_le_sum (fun k _ => norm_nonneg (v k)) (Finset.mem_univ i)) (lt_add_one _)
  filter_upwards [(hv i).norm.eventually_le_const hi] with n hn
  exact ((U n).norm_map (q n i)).symm.trans_le hn

theorem polynomial_cauchy :
    CauchyFourth (fun a b => stdGaussian (commonSpace (U a) (U b)))
      (fun a b => readProjection (leftSensor (U a) (U b)))
      (fun a b => readProjection (rightSensor (U a) (U b)))
      (fun n => polynomial (q n) Finset.univ) := by
  obtain ⟨B,_,hb⟩ := probe_bound U q hq
  refine CauchyFourth.of_pair
    (fun a b => measurePreserving_readProjection (leftSensor (U a) (U b)))
    (fun a b => measurePreserving_readProjection (rightSensor (U a) (U b)))
    (.of_forall fun n => polynomial_mem (q n) 4 (by simp)) ?_
  intro a b ha hb'
  let X n := rightSensor (U (a n)) (U (b n)) ∘ q (b n)
  let Y n := leftSensor (U (a n)) (U (b n)) ∘ q (a n)
  have hx : ∀ᶠ n in atTop, ∀ i, ‖X n i‖ ≤ B := by
    filter_upwards [hb'.eventually hb] with n hn i
    simpa only [X,Function.comp_apply,LinearIsometry.norm_map] using hn i
  have hy : ∀ᶠ n in atTop, ∀ i, ‖Y n i‖ ≤ B := by
    filter_upwards [ha.eventually hb] with n hn i
    simpa only [Y,Function.comp_apply,LinearIsometry.norm_map] using hn i
  have hd (i : Fin m) : Tendsto (fun n => ‖X n i - Y n i‖) atTop (𝓝 0) := by
    obtain ⟨v,hv⟩ := hq i
    have ht := (hv.comp ha).dist (hv.comp hb')
    rw [dist_self] at ht
    refine ht.congr fun n => ?_
    rw [← dist_eq_norm, dist_comm (X n i) (Y n i)]
    exact (cross_dist (U (a n)) (U (b n)) _ _).symm
  simp only [polynomial_read]
  exact tendsto_polynomial_fourth hx hy hd

theorem polynomial_family :
    (∀ n, Continuous (polynomial (q n) Finset.univ)) ∧
    (∃ B : ℝ, ∀ᶠ n in atTop, L2Bound (stdGaussian (E n))
      (fun y => (polynomial (q n) Finset.univ y)^4) B) ∧
    CauchyFourth (fun a b => stdGaussian (commonSpace (U a) (U b)))
      (fun a b => readProjection (leftSensor (U a) (U b)))
      (fun a b => readProjection (rightSensor (U a) (U b)))
      (fun n => polynomial (q n) Finset.univ) := by
  obtain ⟨B,hB,hb⟩ := probe_bound U q hq
  exact ⟨fun n => (polynomial_wick _ _).cont,
    ⟨Real.sqrt (powerCost m 8 * (B^m)^8), hb.mono fun n hn => polynomial_high _ hB hn⟩,
    polynomial_cauchy U q hq⟩

end StressTensor.Local.Remote
end
