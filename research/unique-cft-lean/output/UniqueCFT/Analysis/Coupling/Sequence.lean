module

public import UniqueCFT.Analysis.Coupling.Sample
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Almost sure agreement along a common subsequence

A finite experiment is specified at each accuracy. Convergence of all
of its label masses permits a single increasing extraction with summable
failure probabilities. The samples may reuse the same uniform variable.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Filter MeasureTheory
open scoped Topology ENNReal unitInterval

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [StandardBorelSpace Y] [Nonempty Y]

theorem eventually_sample {J : Type*} [MeasurableSpace J] [MeasurableSingletonClass J]
    [Fintype J] {q : X → J} {r : ℕ → Y → J} (hq : Measurable q) (hr : ∀ n, Measurable (r n))
    (h : ∀ i, Tendsto (fun n => ν (part (r n) i)) atTop (𝓝 (μ (part q i))))
    {ε : ℝ≥0∞} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n in atTop, ∃ f : X × I → Y, MeasurePreserving f (μ.prod volume) ν ∧
      (μ.prod volume) {z | r n (f z) ≠ q z.1} ≤ ε := by
  have hc : (1 : ℝ≥0∞) - ε < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero he.ne'
  have hp (i : J) : ∀ᶠ n in atTop, (1 - ε) * μ (part q i) ≤ ν (part (r n) i) := by
    by_cases hi : μ (part q i) = 0
    · simp [hi]
    exact (h i).eventually_const_le ((ENNReal.mul_lt_mul_left hi (measure_ne_top μ _) hc).trans_eq
      (one_mul _))
  filter_upwards [eventually_all.mpr hp] with n hn
  obtain ⟨f, hf, he⟩ := exists_sample μ ν hq (hr n) (tsub_pos_of_lt he') hc.le hn
  exact ⟨f, hf, he.trans_eq (ENNReal.sub_sub_cancel ENNReal.one_ne_top he'.le)⟩

/-- No topological assumptions on the limiting space enter here. -/
theorem exists_agreement {J : ℕ → Type*} [∀ m, MeasurableSpace (J m)]
    [∀ m, MeasurableSingletonClass (J m)] [∀ m, Fintype (J m)]
    {q : ∀ m, X → J m} {r : ∀ m, ℕ → Y → J m}
    (hq : ∀ m, Measurable (q m)) (hr : ∀ m n, Measurable (r m n))
    (h : ∀ m i, Tendsto (fun n => ν (part (r m n) i)) atTop (𝓝 (μ (part (q m) i)))) :
    ∃ (s : ℕ → ℕ) (f : ℕ → X × I → Y), StrictMono s ∧
      (∀ n, MeasurePreserving (f n) (μ.prod volume) ν) ∧
      ∀ᵐ z ∂μ.prod volume, ∀ᶠ n in atTop, r n (s n) (f n z) = q n z.1 := by
  let b : ℝ≥0∞ := 2⁻¹
  have hb : 0 < b := ENNReal.inv_pos.mpr (by simp)
  have hb' : b < 1 := by
    rw [show b = 1 - b from ENNReal.one_sub_inv_two.symm]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hb.ne'
  obtain ⟨s, hs, he⟩ := extraction_forall_of_eventually fun m => eventually_sample μ ν
    (hq m) (hr m) (h m) (pos_iff_ne_zero.mpr (pow_ne_zero (m+1) hb.ne'))
    (pow_lt_one₀ hb.le hb' (Nat.succ_ne_zero _))
  choose f hf hm using he
  refine ⟨s, f, hs, hf, ?_⟩
  let A n := {z : X × I | r n (s n) (f n z) ≠ q n z.1}
  have hsum : (∑' n, μ.prod volume (A n)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hm)
    simp only [pow_succ, ENNReal.tsum_mul_right, b, ENNReal.tsum_geometric_two]
    finiteness
  filter_upwards [ae_eventually_notMem hsum] with z hz
  exact hz.mono fun _ hn => not_not.mp hn

end UniqueCFT.Coupling

end
