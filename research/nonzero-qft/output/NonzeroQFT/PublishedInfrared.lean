module

public import NonzeroQFT.GriffithsBox
public import NonzeroQFT.SelectionInfrared
public import NonzeroQFT.SelectionPairLimit

/-!
# Free-box temperature limits for the sliding infrared bound

The subcritical-to-critical step of
[Aizenman–Duminil-Copin, Theorem 5.6](https://arxiv.org/html/1912.07973v4#S5.Thmtheorem6)
follows for the free state from finite-box monotonicity and continuity.
The susceptibility uses the comparator's unit coupling and closed lattice cube.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory Set
open scoped Topology

/-- Finite-box Gibbs expectations are continuous in the inverse temperature. -/
theorem continuous_boxSpinProductMoment (r : ℕ) (s : Finset Site) :
    Continuous (fun β => boxSpinProductMoment β r s) := by
  have hw (σ : BoxConfig r) : Continuous (fun β => weight β .free σ) := by
    unfold weight
    fun_prop
  unfold boxSpinProductMoment boxExpectation
  exact (continuous_finsetSum _ fun σ _ => continuous_const.mul (hw σ)).div
    (continuous_finsetSum _ fun σ _ => hw σ) (fun β => (freeBoxWeight_sum_pos β r).ne')

private theorem expectation_boxSpinProductMoment_eq {r : ℕ} {s : Finset Site}
    (hs : s ⊆ box r) (β : ℝ) :
    FiniteSpin.expectation (boxBonds r) (bondExponents r) (fun _ => β) (siteExponents r s) =
      boxSpinProductMoment β r s := by
  apply expectation_boxBonds_eq
  intro σ
  unfold FiniteSpin.monomial
  calc
    _ = ∏ x : ↥(box r), if x.val ∈ s then localSpin .free σ x else 1 := by
      apply Finset.prod_congr rfl
      intro x _
      by_cases hx : x.val ∈ s <;>
        simp [siteExponents, hx, localSpin, x.property, FiniteSpin.sign]
    _ = ∏ x ∈ s, localSpin .free σ x := by
      rw [Finset.prod_coe_sort (box r) (fun x : Site => if x ∈ s then localSpin .free σ x else 1),
        Finset.prod_ite_mem, Finset.inter_eq_right.mpr hs]

/-- Increasing inverse temperature adds a nonnegative copy of each bond. -/
theorem boxSpinProductMoment_mono_temperature {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    {r : ℕ} {s : Finset Site} (hs : s ⊆ box r) :
    boxSpinProductMoment β r s ≤ boxSpinProductMoment γ r s := by
  let S := (boxBonds r) ×ˢ ({false} : Finset Bool)
  let T := (boxBonds r) ×ˢ (Finset.univ : Finset Bool)
  let term (e : BoxBond × Bool) := bondExponents r e.1
  let k (e : BoxBond × Bool) := if e.2 then γ - β else β
  have hST : S ⊆ T := Finset.product_subset_product Finset.Subset.rfl (Finset.subset_univ _)
  have hk (e : BoxBond × Bool) (_ : e ∈ T) : 0 ≤ k e := by
    unfold k
    split <;> linarith
  have hS (σ : BoxConfig r) : FiniteSpin.boltzmann S term k σ =
      FiniteSpin.boltzmann (boxBonds r) (bondExponents r) (fun _ => β) σ := by
    simp [FiniteSpin.boltzmann, S, term, k]
  have hT (σ : BoxConfig r) : FiniteSpin.boltzmann T term k σ =
      FiniteSpin.boltzmann (boxBonds r) (bondExponents r) (fun _ => γ) σ := by
    unfold FiniteSpin.boltzmann
    rw [Finset.sum_product]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    simp [term, k]
    ring
  have h := FiniteSpin.expectation_mono hST term k hk (siteExponents r s)
  have hS' : FiniteSpin.expectation S term k (siteExponents r s) = boxSpinProductMoment β r s := by
    rw [← expectation_boxSpinProductMoment_eq hs β]
    simp only [FiniteSpin.expectation, FiniteSpin.numerator, hS]
  have hT' : FiniteSpin.expectation T term k (siteExponents r s) = boxSpinProductMoment γ r s := by
    rw [← expectation_boxSpinProductMoment_eq hs γ]
    simp only [FiniteSpin.expectation, FiniteSpin.numerator, hT]
  rwa [hS', hT'] at h

private theorem boxSpinProductMoment_zero_of_not_subset (β : ℝ) {r : ℕ} {s : Finset Site}
    (hs : ¬ s ⊆ box r) : boxSpinProductMoment β r s = 0 := by
  obtain ⟨x, hxs, hxr⟩ := Finset.not_subset.mp hs
  have hzero (σ : BoxConfig r) : ∏ y ∈ s, localSpin .free σ y = 0 :=
    Finset.prod_eq_zero hxs (by simp [localSpin, hxr])
  simp [boxSpinProductMoment, boxExpectation, hzero]

private theorem boxSpinProductMoment_le_one' (β : ℝ) (r : ℕ) (s : Finset Site) :
    boxSpinProductMoment β r s ≤ 1 := by
  by_cases hs : s ⊆ box r
  · rw [← expectation_boxSpinProductMoment_eq hs β, FiniteSpin.expectation]
    apply (div_le_iff₀ (FiniteSpin.partition_pos _ _ _)).2
    rw [one_mul, FiniteSpin.numerator, FiniteSpin.numerator]
    apply Finset.sum_le_sum
    intro σ _
    rw [FiniteSpin.monomial_zero, mul_one]
    exact mul_le_of_le_one_right (Real.exp_nonneg _)
      ((le_abs_self _).trans_eq (FiniteSpin.monomial_abs _ _))
  · rw [boxSpinProductMoment_zero_of_not_subset β hs]
    exact zero_le_one

private theorem monotone_boxSpinProductMoment {β : ℝ} (hβ : 0 ≤ β) (s : Finset Site) :
    Monotone (fun r => boxSpinProductMoment β r s) := by
  intro r R hrR
  change boxSpinProductMoment β r s ≤ boxSpinProductMoment β R s
  by_cases hs : s ⊆ box r
  · exact freeBoxMomentMonotonicity hβ s hrR hs
  rw [boxSpinProductMoment_zero_of_not_subset β hs]
  by_cases hR : s ⊆ box R
  · exact boxSpinProductMoment_nonneg hβ hR
  · rw [boxSpinProductMoment_zero_of_not_subset β hR]

/-- The free infinite-volume spin product at inverse temperature `β ≥ 0`, obtained
as the supremum of its monotone finite-volume approximants. -/
def freeSpinProductMoment (β : ℝ) (s : Finset Site) : ℝ :=
  ⨆ r, boxSpinProductMoment β r s

private theorem bddAbove_boxSpinProductMoment (β : ℝ) (s : Finset Site) :
    BddAbove (range fun r => boxSpinProductMoment β r s) :=
  ⟨1, fun _ ⟨r, hr⟩ => hr ▸ boxSpinProductMoment_le_one' β r s⟩

/-- Free-box spin products tend to their supremum at every nonnegative inverse temperature. -/
theorem tendsto_boxSpinProductMoment_atTop {β : ℝ} (hβ : 0 ≤ β) (s : Finset Site) :
    Tendsto (fun r => boxSpinProductMoment β r s) atTop (𝓝 (freeSpinProductMoment β s)) :=
  tendsto_atTop_ciSup (monotone_boxSpinProductMoment hβ s) (bddAbove_boxSpinProductMoment β s)

/-- The free state exists at every nonnegative inverse temperature. -/
theorem exists_freeBoundaryState_of_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    ∃ ν : ProbabilityMeasure SpinConfiguration, IsFreeBoundaryState β ν :=
  exists_freeBoundaryState_of_moment_tendsto β
    (fun s => ⟨_, tendsto_boxSpinProductMoment_atTop hβ s⟩)

theorem freeSpinProductMoment_mono_temperature {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    (s : Finset Site) : freeSpinProductMoment β s ≤ freeSpinProductMoment γ s := by
  apply le_of_tendsto_of_tendsto (tendsto_boxSpinProductMoment_atTop hβ s)
    (tendsto_boxSpinProductMoment_atTop (hβ.trans hβγ) s)
  filter_upwards [eventually_subset_box s] with r hr
  exact boxSpinProductMoment_mono_temperature hβ hβγ hr

/-- The free-state spin products are continuous from smaller positive inverse temperatures.
Monotonicity bounds them from above, and a single sufficiently
large finite box followed by finite-volume continuity bounds them from below. -/
theorem tendsto_freeSpinProductMoment_from_below (β : ℝ) (s : Finset Site) :
    Tendsto (fun γ => freeSpinProductMoment γ s) (𝓝[Ioo 0 β] β)
      (𝓝 (freeSpinProductMoment β s)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨r, hr⟩ := exists_lt_of_lt_ciSup (by simpa only [freeSpinProductMoment] using ha)
    have hlim : Tendsto (fun γ => boxSpinProductMoment γ r s) (𝓝[Ioo 0 β] β)
        (𝓝 (boxSpinProductMoment β r s)) :=
      (continuous_boxSpinProductMoment r s).continuousAt.continuousWithinAt
    filter_upwards [hlim.eventually_const_lt hr] with γ hγ
    exact hγ.trans_le (le_ciSup (bddAbove_boxSpinProductMoment γ s) r)
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact (freeSpinProductMoment_mono_temperature hγ.1.le hγ.2.le s).trans_lt hb

private theorem boxSpinProductMoment_beta_zero (r : ℕ) {s : Finset Site} (hne : s.Nonempty) :
    boxSpinProductMoment 0 r s = 0 := by
  by_cases hs : s ⊆ box r
  · rw [← expectation_boxSpinProductMoment_eq hs 0, FiniteSpin.expectation]
    have hnum : FiniteSpin.numerator (boxBonds r) (bondExponents r) (fun _ => 0) (siteExponents r s) = 0 := by
      simp only [FiniteSpin.numerator, FiniteSpin.boltzmann, zero_mul, Finset.sum_const_zero,
        Real.exp_zero, one_mul, FiniteSpin.monomial]
      rw [← Fintype.prod_sum (κ := fun _ : ↥(box r) => Bool)
        (fun i b => FiniteSpin.sign b ^ siteExponents r s i)]
      obtain ⟨x, hx⟩ := hne
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨x, hs hx⟩ : ↥(box r)))
      simp [siteExponents, hx, FiniteSpin.sign]
    rw [hnum, zero_div]
  · exact boxSpinProductMoment_zero_of_not_subset 0 hs

/-- The two-point function of the free lattice law at any nonnegative inverse temperature. -/
def freeSpinCorrelation (β : ℝ) (x : Site) : ℝ :=
  if x = 0 then 1 else freeSpinProductMoment β {0, x}

/-- The free-box supremum agrees with the integral against any free boundary state. -/
theorem IsFreeBoundaryState.freeSpinCorrelation_eq {β : ℝ} (hβ : 0 ≤ β)
    {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν) (x : Site) :
    freeSpinCorrelation β x = ∫ σ, spinValue σ 0 * spinValue σ x ∂ν.toMeasure := by
  by_cases hx : x = 0
  · subst x
    have h (σ : SpinConfiguration) : spinValue σ 0 * spinValue σ 0 = 1 := by
      cases hσ : σ 0 <;> simp [spinValue, hσ]
    simp [freeSpinCorrelation, h]
  · have hmem : (0 : Site) ∉ ({x} : Finset Site) := by
      simpa only [Finset.mem_singleton] using Ne.symm hx
    have hbox (r : ℕ) : boxSpinProductMoment β r {0, x} =
        boxExpectation r β .free (fun σ => localSpin .free σ 0 * localSpin .free σ x) := by
      simp only [boxSpinProductMoment, Finset.prod_insert hmem, Finset.prod_singleton]
    have hlim := (tendsto_boxSpinProductMoment_atTop hβ {0, x}).congr' (Eventually.of_forall hbox)
    rw [freeSpinCorrelation, ite_eq_right hx]
    exact tendsto_nhds_unique hlim (hν.tendsto_pair 0 x)

theorem freeSpinCorrelation_critical_eq (ν : CriticalState) (x : Site) :
    freeSpinCorrelation criticalBeta x = spinCorrelation ν x :=
  ν.property.freeSpinCorrelation_eq criticalBeta_nonneg x

theorem tendsto_freeSpinCorrelation_from_below (β : ℝ) (x : Site) :
    Tendsto (fun γ => freeSpinCorrelation γ x) (𝓝[Ioo 0 β] β)
      (𝓝 (freeSpinCorrelation β x)) := by
  by_cases hx : x = 0
  · simpa only [freeSpinCorrelation, ite_eq_left hx] using tendsto_const_nhds (x := (1 : ℝ))
  · simpa only [freeSpinCorrelation, ite_eq_right hx] using tendsto_freeSpinProductMoment_from_below β {0, x}

/-- Susceptibility on the same closed lattice cube used at the critical point. -/
def freeBoxSusceptibility (β : ℝ) (r : ℕ) : ℝ := ∑ x ∈ box r, freeSpinCorrelation β x

theorem freeBoxSusceptibility_critical_eq (ν : CriticalState) (r : ℕ) :
    freeBoxSusceptibility criticalBeta r = boxSusceptibility ν r := by
  simp only [freeBoxSusceptibility, boxSusceptibility, freeSpinCorrelation_critical_eq ν]

theorem tendsto_freeBoxSusceptibility_from_below (β : ℝ) (r : ℕ) :
    Tendsto (fun γ => freeBoxSusceptibility γ r) (𝓝[Ioo 0 β] β)
      (𝓝 (freeBoxSusceptibility β r)) :=
  tendsto_finsetSum (box r) (fun x _ => tendsto_freeSpinCorrelation_from_below β x)

/-- At zero coupling the spins are independent, so only the origin contributes. -/
theorem freeBoxSusceptibility_beta_zero (r : ℕ) : freeBoxSusceptibility 0 r = 1 := by
  have hzero (x : Site) : freeSpinProductMoment 0 {0, x} = 0 := by
    simp only [freeSpinProductMoment, boxSpinProductMoment_beta_zero _ (Finset.insert_nonempty _ _), ciSup_const]
  simp [freeBoxSusceptibility, freeSpinCorrelation, hzero, box, Fintype.mem_piFinset]

/-- Aizenman–Duminil-Copin's subcritical estimate (5.24) transfers to the critical
free state with the same dimension-dependent constant and with the factor `1 / βc`
absorbed into the definition of `SelectionSlidingInfrared`. -/
theorem selectionSlidingInfrared_of_subcritical {C : ℝ} (hC : 0 < C)
    (hsub : ∀ β ∈ Ioo 0 criticalBeta, ∀ r k : ℕ, 0 < k → k ≤ r →
      freeBoxSusceptibility β r / (r : ℝ) ^ 2 ≤ C / β * (freeBoxSusceptibility β k / (k : ℝ) ^ 2))
    (ν : CriticalState) : SelectionSlidingInfrared ν := by
  rcases eq_or_lt_of_le criticalBeta_nonneg with hβ | hβ
  · refine ⟨1, zero_lt_one, fun r k hk hkr => ?_⟩
    simp only [← freeBoxSusceptibility_critical_eq ν, ← hβ, freeBoxSusceptibility_beta_zero, one_mul]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hkr) 2)
  refine ⟨C / criticalBeta, div_pos hC hβ, fun r k hk hkr => ?_⟩
  let l := 𝓝[Ioo (0 : ℝ) criticalBeta] criticalBeta
  have : l.NeBot := by
    change (𝓝[Ioo (0 : ℝ) criticalBeta] criticalBeta).NeBot
    rw [nhdsWithin_Ioo_eq_nhdsLT hβ]
    exact nhdsLT_neBot_of_exists_lt ⟨0, hβ⟩
  have hlim (n : ℕ) : Tendsto (fun β => freeBoxSusceptibility β n / (n : ℝ) ^ 2) l
      (𝓝 (boxSusceptibility ν n / (n : ℝ) ^ 2)) := by
    rw [← freeBoxSusceptibility_critical_eq ν]
    exact (tendsto_freeBoxSusceptibility_from_below criticalBeta n).div_const _
  have hparam : Tendsto (fun β : ℝ => C / β) l (𝓝 (C / criticalBeta)) :=
    tendsto_const_nhds.div (show Tendsto id l (𝓝 criticalBeta) from nhdsWithin_le_nhds) hβ.ne'
  apply le_of_tendsto_of_tendsto (hlim r) (hparam.mul (hlim k))
  filter_upwards [(show Ioo (0 : ℝ) criticalBeta ∈ l from self_mem_nhdsWithin)] with β hβ
  exact hsub β hβ r k hk hkr

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
