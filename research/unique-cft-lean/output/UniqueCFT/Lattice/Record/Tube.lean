module

public import UniqueCFT.Lattice.Record.Gain
public import UniqueCFT.Lattice.Narrow.Event
public import UniqueCFT.Lattice.Narrow.Separation

/-!
# Reading a narrow band from a distant quantum endpoint

The constants depend on an upper bound for the variation of the curve
and a lower bound for the physical separation. The power comes from
strict sliding, the square-root loss in the classical chain estimate,
and the fourth-root modulus of mutual information.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Narrow Entropy

/-- A gain estimate for each individual conditioning pattern. The curve,
the position of the lattice and the enclosing box are all quantified
after the constants. -/
def TubePairGain (L D η C β : ℝ) : Prop :=
  ∀ {n : ℕ} {k S U : Finset PlaneSite} (hk : k ⊆ planeBox n) (p : Pattern k),
    S ⊆ planeBox n \ k → U ⊆ planeBox n \ k →
    ∀ {a δ u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ},
    0 < a → 0 ≤ δ → δ + a ≤ η →
    BoundedVariationOn γ (Set.Icc u v) → (eVariationOn γ (Set.Icc u v)).toReal ≤ L →
    (∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i)) →
    (∀ i ∈ S, ∀ j ∈ U, D / 4 ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) →
    Pinned.gain (planePinnedLaw hk p) (planeBox n \ k) S U ≤ C * (δ + a) ^ β

/-- The same bound under a fixed separation from the whole curve. -/
def TubeGain (L D η C β : ℝ) : Prop :=
  ∀ {n : ℕ} {k S U : Finset PlaneSite} (hk : k ⊆ planeBox n) (p : Pattern k),
    S ⊆ planeBox n \ k → U ⊆ planeBox n \ k →
    ∀ {a δ u v : ℝ} {γ : ℝ → ℂ} {ω : Circle × ℂ},
    0 < a → 0 ≤ δ → δ + a ≤ η →
    BoundedVariationOn γ (Set.Icc u v) → (eVariationOn γ (Set.Icc u v)).toReal ≤ L →
    (∀ i ∈ S, InTube γ u v δ (a • Sweep.position ω i)) →
    (∀ j ∈ U, ∀ t ∈ Set.Icc u v, D ≤ dist (a • Sweep.position ω j) (γ t)) →
    Pinned.gain (planePinnedLaw hk p) (planeBox n \ k) S U ≤ C * (δ + a) ^ β

private theorem cost_mono (q : Power) {L L' D : ℝ} (h : L ≤ L') (hD : 0 < D) :
    q.cost L D ≤ q.cost L' D := by
  have hc := q.hC
  unfold Power.cost
  gcongr

private theorem choose_small (q : Power) {D : ℝ} (hD : 0 < D) {b : ℕ} (hb : 1 ≤ b) :
    ∃ η : ℝ, 0 < η ∧ ∀ a δ : ℝ, 0 < a → 0 ≤ δ → δ + a ≤ η →
      a ≤ D / 64 ∧ δ ≤ D / 2 ∧ 3 * (q.b : ℝ) * (δ + a) ≤ D / 64 ∧
        b ≤ ⌈(D / 64) / a⌉₊ := by
  have hq := q.hb
  refine ⟨min (D / 64) (min ((D / 64) / (3 * q.b)) ((D / 64) / b)), by positivity, ?_⟩
  intro a δ ha hδ h
  obtain ⟨h₁, h'⟩ := le_min_iff.mp h
  obtain ⟨h₂, h₃⟩ := le_min_iff.mp h'
  refine ⟨by linarith, by linarith, (le_div_iff₀' (by positivity)).mp h₂, ?_⟩
  have h₄ : a ≤ (D / 64) / b := (le_add_of_nonneg_left hδ).trans h₃
  have h₅ := (le_div_iff₀' (by positivity)).mp h₄
  exact Nat.cast_le.mp (((le_div_iff₀ ha).mpr h₅).trans (Nat.le_ceil _))

/-- Quantitative uniform estimate at the explicit positive power. -/
theorem exists_tube_pair_gain_of_power (ν : CriticalState) (q : Power) {L D : ℝ}
    (hL : 0 ≤ L) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ TubePairGain L D η C ((2 * q.α - 1) / 8) := by
  have hD' : 0 < D / 64 := by positivity
  obtain ⟨d, hd⟩ := exists_nat_ge ((L + D) / (D / 64))
  obtain ⟨b, C, hb, hC, hbound⟩ := exists_gain_bound ν d
  obtain ⟨η, hη, hsmall⟩ := choose_small q hD hb
  have hc := q.cost_pos hL hD'
  refine ⟨η, C * q.cost L (D / 64) ^ (1 / 4 : ℝ), hη, by positivity, ?_⟩
  intro n k S U hk p hS hU a δ u v γ ω ha hδ hs hγ hl ht hfar
  let R := ⌈(D / 64) / a⌉₊
  let l := (eVariationOn γ (Set.Icc u v)).toReal
  have hl₀ : 0 ≤ l := ENNReal.toReal_nonneg
  obtain ⟨ha', hδ', hcut, hR⟩ := hsmall a δ ha hδ hs
  have hR' : D / 64 ≤ a * R := (div_le_iff₀' ha).mp (Nat.le_ceil _)
  have hd' : l + 2 * δ ≤ d * (D / 64) :=
    (add_le_add hl (by linarith only [hδ'])).trans ((div_le_iff₀ hD').mp hd)
  have hcenter : ∃ o : Site, ∀ i ∈ S, latticeRadius (planeEmbed i - o) ≤ d * R := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact ⟨0, by simp⟩
    · exact ⟨planeEmbed j, fun _ hi => tube_radius ha hγ ht hR' hd' hi hj⟩
  obtain ⟨o, ho⟩ := hcenter
  have hdist : ∀ i ∈ S, ∀ j ∈ U, 7 * R ≤ latticeRadius (planeEmbed j - planeEmbed i) :=
    fun i hi j hj => by
      have hu := Nat.ceil_lt_add_one (show 0 ≤ D / 64 / a by positivity)
      have hc₀ := mul_lt_mul_of_pos_left hu ha
      rw [mul_add, mul_div_cancel₀ _ ha.ne'] at hc₀
      have he : (7 : ℝ) * (R : ℝ) ≤ (latticeRadius (planeEmbed j - planeEmbed i) : ℝ) := by
        apply (mul_le_mul_iff_right₀ ha).mp
        unfold R
        linarith only [hc₀, ha', hfar i hi j hj, hD]
      exact_mod_cast he
  have hval : VariationAt hk p (hS.trans Finset.sdiff_subset) R
      (q.cost l (D / 64) * (δ + a) ^ (q.α - 1 / 2)) :=
    fun _ h => q.eventVariation_of_radius _ ha hδ hD' hcut hγ ht hR' h 0 _ _
  have hc' := q.cost_pos hl₀ hD'
  refine (hbound hk p o R hR hS hU ho hdist _ (by positivity) hval).trans ?_
  have he := q.quarter_cost l (K := 1) zero_le_one hD' (show 0 ≤ δ + a by positivity)
  rw [one_mul, one_mul] at he
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hc'.le (cost_mono q hl hD') (by norm_num)) hC.le) (by positivity)

theorem exists_tube_gain_of_power (ν : CriticalState) (q : Power) {L D : ℝ}
    (hL : 0 ≤ L) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ TubeGain L D η C ((2 * q.α - 1) / 8) := by
  obtain ⟨η, C, hη, hC, h⟩ := exists_tube_pair_gain_of_power ν q hL hD
  refine ⟨min η (D / 2), C, by positivity, hC, ?_⟩
  intro n k S U hk p hS hU a δ u v γ ω ha hδ hs hγ hl ht hfar
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hs
  exact h hk p hS hU ha hδ h₁ hγ hl ht fun i hi j hj =>
    tube_separation ha (by linarith only [ha, h₂]) (ht i hi) (hfar j hj)

/-- A single strict sliding exponent works for all bounded-variation
curves and all positive separations. -/
theorem exists_tube_gain (ν : CriticalState) :
    ∃ α : ℝ, 1 / 2 < α ∧ α < 3 / 4 ∧ ∀ L D : ℝ, 0 ≤ L → 0 < D →
      ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ TubeGain L D η C ((2 * α - 1) / 8) := by
  obtain ⟨q⟩ := exists_power ν
  exact ⟨q.α, q.hα, q.upper, fun _ _ hL hD => exists_tube_gain_of_power ν q hL hD⟩

end UniqueCFT.Record
end
