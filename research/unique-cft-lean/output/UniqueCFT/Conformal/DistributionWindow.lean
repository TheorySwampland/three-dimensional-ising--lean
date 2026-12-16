module

public import UniqueCFT.Conformal.DistributionProduct
public import UniqueCFT.Conformal.DistributionParts

/-! Products of small bumps around configurations with distinct times
detect a continuous Ward residual. Only C¹ regularity away from collisions
is needed for this passage from the integral to the pointwise equation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable {n : ℕ} {Δ : ℝ} {K : CorrelationKernel}

private theorem eventually_distinct_times {x : Config 2 n}
    (hx : Function.Injective (fun i => x i 0)) :
    ∀ᶠ y in 𝓝 x, Function.Injective (fun i => y i 0) := by
  change ∀ᶠ y in 𝓝 x, ∀ i j : Fin n, y i 0 = y j 0 → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  have hc : Continuous (fun y : Config 2 n => y i 0 - y j 0) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.mpr (hx.ne hij))] with y hy
  exact fun h => (hy (sub_eq_zero.mpr h)).elim

/-- A separated product bump can be localized to any prescribed neighborhood
of a configuration whose time coordinates differ pairwise. -/
theorem exists_time_separated_bump {x : Config 2 n}
    (hx : Function.Injective (fun i => x i 0)) {U : Set (Config 2 n)} (hu : U ∈ 𝓝 x) :
    ∃ f : Fin n → RealTest, (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) ∧
      TimeSeparatedTest f ∧ tsupport (wardProduct f) ⊆ U ∧
      (∀ y, 0 ≤ wardProduct f y) ∧ wardProduct f x = 1 := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hu (eventually_distinct_times hx))
  let b (i : Fin n) : ContDiffBump (x i) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : Fin n → RealTest := fun i => (b i).hasCompactSupport.toSchwartzMap (b i).contDiff
  have hs (i : Fin n) : tsupport (f i : Point 2 → ℝ) = closedBall (x i) r :=
    (b i).tsupport_eq
  refine ⟨f, fun i => (b i).hasCompactSupport, ?_, ?_, ?_, ?_⟩
  · intro i j hij u hu' v hv' huv
    rw [hs] at hu' hv'
    let y := Function.update (Function.update x i u) j v
    have hy : y ∈ closedBall x r := by
      apply (dist_pi_le_iff hr.le).mpr
      intro k
      by_cases hkj : k = j
      · subst k
        simpa only [y, Function.update_self] using (mem_closedBall.mp hv')
      by_cases hki : k = i
      · subst k
        simpa only [y, Function.update_of_ne hij, Function.update_self] using (mem_closedBall.mp hu')
      simp only [y, Function.update_of_ne hkj, Function.update_of_ne hki, dist_self, hr.le]
    have ht : Function.Injective (fun k => y k 0) := (hb hy).2
    apply hij
    apply ht
    simpa only [y, Function.update_self, Function.update_of_ne hij] using huv
  · intro y hy
    have hm := tsupport_wardProduct f hy
    have hy' : y ∈ closedBall x r := by
      apply (dist_pi_le_iff hr.le).mpr
      intro i
      exact mem_closedBall.mp ((hs i) ▸ hm i)
    exact (hb hy').1
  · exact fun y => Finset.prod_nonneg fun i _ => (b i).nonneg
  · exact Finset.prod_eq_one fun i _ =>
      (b i).one_of_mem_closedBall (mem_closedBall_self (b i).rIn_pos.le)

/-- Pairwise time separation of supports implies distinct times on the
whole closed support, including the boundary of the product window. -/
theorem TimeSeparatedTest.distinct_times {f : Fin n → RealTest} (ht : TimeSeparatedTest f)
    {x : Config 2 n} (hx : x ∈ tsupport (wardProduct f)) :
    Function.Injective (fun i => x i 0) := by
  intro i j h
  by_contra hij
  have hm := tsupport_wardProduct f hx
  exact ht hij (x i) (hm i) (x j) (hm j) h

/-- At fixed order, the weak equation for compact tensor tests is equivalent
to the pointwise equation on configurations with distinct times. -/
theorem weakTimeWardAt_iff_pointwise (hs : ContDiffOn ℝ 1 (K n) {x | Function.Injective x}) :
    WeakTimeWardAt Δ K n ↔
      ∀ x : Config 2 n, Function.Injective (fun i => x i 0) → timeWardOperator Δ (K n) x = 0 := by
  constructor
  · intro hw x hx
    let R := timeWardOperator Δ (K n)
    have hxi : Function.Injective x := fun _ _ h => hx (congrFun h 0)
    have hR : ContinuousAt R x := continuousAt_timeWardOperator hs Δ hxi
    by_contra hn
    have hp : 0 < R x * R x := mul_self_pos.mpr hn
    have hb : ∀ᶠ y in 𝓝 x, 0 < R x * R y :=
      continuousAt_const.eventually_lt (continuousAt_const.mul hR) hp
    obtain ⟨f, hf, ht, hsub, hnn, hfx⟩ := exists_time_separated_bump hx hb
    have hd (y) (hy : y ∈ tsupport (wardProduct f)) := ht.injective hy
    have hc := hasCompactSupport_wardProduct hf
    have hsm : ContDiff ℝ 1 (wardProduct f) := (contDiff_wardProduct f).of_le (by simp)
    have hi := integrable_timeWardOperator_mul hs hsm hc hd Δ
    have hv : (∫ y, R y * wardProduct f y) = 0 :=
      (integral_ward_by_parts hs hsm hc hd Δ).symm.trans (hw f hf ht)
    let g := fun y => R x * (R y * wardProduct f y)
    have hig : Integrable g volume := hi.const_mul (R x)
    have hgn : 0 ≤ g := by
      intro y
      change 0 ≤ R x * (R y * wardProduct f y)
      rw [← mul_assoc]
      by_cases hy : y ∈ tsupport (wardProduct f)
      · exact mul_nonneg (le_of_lt (hsub hy)) (hnn y)
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hgc : ContinuousAt g x :=
      continuousAt_const.mul (hR.mul hsm.continuous.continuousAt)
    have hgx : 0 < g x := by simpa [g, hfx] using hp
    have hpos : 0 < ∫ y, g y := (integral_pos_iff_support_of_nonneg hgn hig).mpr
      (volume.measure_pos_of_mem_nhds (hgc.eventually_ne hgx.ne'))
    simp only [g, integral_const_mul, hv, mul_zero, lt_self_iff_false] at hpos
  · intro h f hf ht
    have hsm : ContDiff ℝ 1 (wardProduct f) := (contDiff_wardProduct f).of_le (by simp)
    rw [integral_ward_by_parts hs hsm (hasCompactSupport_wardProduct hf)
      (fun _ hx => ht.injective hx)]
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun y => by
      by_cases hy : y ∈ tsupport (wardProduct f)
      · simp [h y (ht.distinct_times hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]

end UniqueCFT
end
