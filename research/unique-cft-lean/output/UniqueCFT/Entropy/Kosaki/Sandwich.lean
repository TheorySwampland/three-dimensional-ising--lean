module

public import UniqueCFT.Entropy.Kosaki.Envelope
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Passing one-sided pointwise comparisons to a two-sided entropy bound.
The test used for the upper estimate may depend on the regularization,
the spectral parameter and the lattice index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory
open scoped Topology

/-- Scalar properties of the exact optimal values of a sequence of pairs
of normalized densities. No restriction is imposed on the dimensions. -/
structure TestSequence (F : ℕ → ℝ → ℝ) : Prop where
  integrable (n : ℕ) : IntegrableOn (integrand (F n)) (Ioi 0)
  lower (n : ℕ) (t : ℝ) : 0 < t → 1 / (1 + t) ≤ F n t
  upper (n : ℕ) (t : ℝ) : 0 < t → F n t ≤ 1 / t

/-- An upper comparison at fixed regularization. The regularized second
density dominates a times the unregularized reference. -/
structure UpperComparison (I : ℕ → ℝ) (G : ℝ → ℝ) (a : ℝ) where
  F : ℕ → ℝ → ℝ
  tests : TestSequence F
  cap : ℝ
  bounded (n : ℕ) (t : ℝ) : 0 < t → F n t ≤ cap
  majorizes (n : ℕ) : I n ≤ entropyIntegral (F n)
  outer (t : ℝ) : 0 < t → limsup (fun n => F n t) atTop ≤ scaledReference G a t

variable {F : ℕ → ℝ → ℝ} {I : ℕ → ℝ} {L G : ℝ → ℝ} {a : ℝ}

theorem TestSequence.positive (h : TestSequence F) (n : ℕ) (t : ℝ) (ht : 0 < t) :
    0 ≤ integrand (F n) t :=
  sub_nonneg.mpr (h.lower n t ht)

theorem TestSequence.integral_nonneg (h : TestSequence F) (n : ℕ) :
    0 ≤ entropyIntegral (F n) :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => h.positive n t ht

theorem TestSequence.inner_integrand (h : TestSequence F)
    (hinner : ∀ t : ℝ, 0 < t → L t ≤ liminf (fun n => F n t) atTop)
    (t : ℝ) (ht : 0 < t) :
    integrand L t ≤ liminf (fun n => integrand (F n) t) atTop := by
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun n => F n t) :=
    isBoundedUnder_of_eventually_ge (.of_forall fun n => h.lower n t ht)
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => F n t) :=
    isBoundedUnder_of_eventually_le (.of_forall fun n => h.upper n t ht)
  unfold integrand
  rw [liminf_sub_const _ _ _ hu.isCoboundedUnder_ge hl]
  exact sub_le_sub (hinner t ht) le_rfl

theorem TestSequence.inner_bound (h : TestSequence F)
    (hL : IntegrableOn (integrand L) (Ioi 0))
    (hinner : ∀ t : ℝ, 0 < t → L t ≤ liminf (fun n => F n t) atTop)
    (hlo : ∀ n, entropyIntegral (F n) ≤ I n)
    (hbd : IsBoundedUnder (· ≤ ·) atTop I) :
    entropyIntegral L ≤ liminf I atTop := by
  have hlim := h.inner_integrand hinner
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le hbd.isCoboundedUnder_ge
  filter_upwards [eventually_integral_ge_of_liminf h.integrable hL h.positive hlim hε] with n hn
  exact hn.trans (hlo n)

theorem UpperComparison.dominated (A : UpperComparison I G a)
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    integrand (A.F n) t ≤ envelope A.cap t :=
  integrand_le_envelope ht (A.bounded n t ht) (A.tests.upper n t ht)

theorem UpperComparison.boundedAbove (A : UpperComparison I G a) :
    IsBoundedUnder (· ≤ ·) atTop I :=
  isBoundedUnder_of_eventually_le (.of_forall fun n =>
    (A.majorizes n).trans (setIntegral_mono_on (A.tests.integrable n)
      (integrableOn_envelope A.cap) measurableSet_Ioi (A.dominated n)))

theorem UpperComparison.outer_bound (A : UpperComparison I G a)
    (hG : IntegrableOn (integrand G) (Ioi 0)) (ha : 0 < a)
    (hbd : IsBoundedUnder (· ≥ ·) atTop I) :
    limsup I atTop ≤ entropyIntegral G - Real.log a := by
  obtain ⟨hi, he⟩ := scaledReference_integral hG ha
  rw [← he]
  have hlim (t : ℝ) (ht : 0 < t) : limsup (fun n => integrand (A.F n) t) atTop ≤
      integrand (scaledReference G a) t := by
    have hl : IsBoundedUnder (· ≥ ·) atTop (fun n => A.F n t) :=
      isBoundedUnder_of_eventually_ge (.of_forall fun n => A.tests.lower n t ht)
    have hu : IsBoundedUnder (· ≤ ·) atTop (fun n => A.F n t) :=
      isBoundedUnder_of_eventually_le (.of_forall fun n => A.tests.upper n t ht)
    unfold integrand
    rw [limsup_sub_const _ _ _ hu hl.isCoboundedUnder_le]
    exact sub_le_sub (A.outer t ht) le_rfl
  refine le_of_forall_pos_le_add fun ε hε => ?_
  apply limsup_le_of_le hbd.isCoboundedUnder_le
  filter_upwards [eventually_integral_le_of_limsup A.tests.integrable hi
    (integrableOn_envelope A.cap) A.dominated hlim hε] with n hn
  exact (A.majorizes n).trans hn

/-- The inner and outer limiting algebras need not agree. The upper
regularization cost disappears as the mixture parameter decreases to zero. -/
theorem entropy_sandwich (hF : TestSequence F) (hlo : ∀ n, entropyIntegral (F n) ≤ I n)
    (hL : IntegrableOn (integrand L) (Ioi 0))
    (hG : IntegrableOn (integrand G) (Ioi 0))
    (hinner : ∀ t : ℝ, 0 < t → L t ≤ liminf (fun n => F n t) atTop)
    (houter : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Nonempty (UpperComparison I G ((1 - ε) ^ 2))) :
    entropyIntegral L ≤ liminf I atTop ∧ liminf I atTop ≤ limsup I atTop ∧
      limsup I atTop ≤ entropyIntegral G := by
  have hb : IsBoundedUnder (· ≥ ·) atTop I :=
    isBoundedUnder_of_eventually_ge (.of_forall fun n => (hF.integral_nonneg n).trans (hlo n))
  obtain ⟨A⟩ := houter (1/4) (by norm_num) (by norm_num)
  refine ⟨hF.inner_bound hL hinner hlo A.boundedAbove, liminf_le_limsup A.boundedAbove hb, ?_⟩
  have ht : Tendsto (fun ε : ℝ => (1 - ε) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hid.const_sub 1).pow 2
  have hu : Tendsto (fun ε : ℝ => entropyIntegral G - Real.log ((1 - ε) ^ 2))
      (𝓝[>] 0) (𝓝 (entropyIntegral G)) := by
    simpa using (ht.log one_ne_zero).const_sub (entropyIntegral G)
  apply ge_of_tendsto hu
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hε'
  obtain ⟨B⟩ := houter ε hε hε'
  exact B.outer_bound hG (pow_pos (sub_pos.mpr (lt_trans hε' (by norm_num))) _) hb

end UniqueCFT.Entropy.Kosaki
end
