module

public import StressTensor.Local.Product
public import UniqueCFT.Observation.Entropy.UpperLimit
import Mathlib.Tactic.Positivity

/-! From pairwise estimates along arbitrary meshes to a single
two-index Cauchy estimate, including the exterior Wick factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory UniqueCFT.Observation
open scoped Topology

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    {Z : ℕ → ℕ → Type*} [∀ m n, MeasurableSpace (Z m n)]
    {μ : ∀ n, Measure (E n)} {ρ : ∀ m n, Measure (Z m n)}
    {U : ∀ m n, Z m n → E m} {V : ∀ m n, Z m n → E n}
    {p q : ∀ n, E n → ℝ} {A B : ℝ}

/-- A sequential criterion which permits distinct subsequences. -/
theorem eventually_pair {P : ℕ → ℕ → Prop}
    (h : ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
      ∀ᶠ n in atTop, P (a n) (b n)) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, P m n := by
  by_contra he
  have ht : ∀ N, ∃ m, N ≤ m ∧ ∃ n, N ≤ n ∧ ¬ P m n := by
    intro N
    obtain ⟨m,hm,hn⟩ := frequently_atTop.mp (not_eventually.mp he) N
    exact ⟨m,hm,frequently_atTop.mp (not_eventually.mp hn) N⟩
  choose a ha b hb hbad using ht
  obtain ⟨n,hn⟩ := (h a b (tendsto_atTop_mono ha tendsto_id)
    (tendsto_atTop_mono hb tendsto_id)).exists
  exact hbad n hn

omit [∀ n, MeasurableSpace (E n)] in
theorem CauchyDensity.of_pair
    (h : ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
      LimL2Bound atTop (fun n => ρ (a n) (b n)) (fun n z =>
        p (b n) (V (a n) (b n) z) - p (a n) (U (a n) (b n) z)) 0) :
    CauchyDensity ρ U V p := by
  intro ε hε
  exact eventually_pair fun a b ha hb => h a b ha hb ε hε

omit [∀ n, MeasurableSpace (E n)] in
def CauchyFourth (ρ : ∀ m n, Measure (Z m n)) (U : ∀ m n, Z m n → E m)
    (V : ∀ m n, Z m n → E n) (q : ∀ n, E n → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    L2Bound (ρ m n) (fun z => (q n (V m n z) - q m (U m n z)) ^ 2) η

theorem square_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (h : MemLp f 4 μ) : MemLp (fun x => f x ^ 2) 2 μ := by
  refine (memLp_two_iff_integrable_sq (h.aestronglyMeasurable.pow 2)).mpr ?_
  have h₄ : MemLp f ((4:ℕ) : ENNReal) μ := by simpa using h
  have hi := h₄.integrable_norm_pow (by decide)
  simp only [Real.norm_eq_abs, (show Even (4:ℕ) by decide).pow_abs] at hi
  simpa only [Pi.pow_apply,← pow_mul,show 2*2 = (4:ℕ) from rfl] using hi

theorem CauchyFourth.of_pair (hu : ∀ m n, MeasurePreserving (U m n) (ρ m n) (μ m))
    (hv : ∀ m n, MeasurePreserving (V m n) (ρ m n) (μ n))
    (hq : ∀ᶠ n in atTop, MemLp (q n) 4 (μ n))
    (h : ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
      Tendsto (fun n => ∫ z, (q (b n) (V (a n) (b n) z) -
        q (a n) (U (a n) (b n) z)) ^ 4 ∂ρ (a n) (b n)) atTop (𝓝 0)) :
    CauchyFourth ρ U V q := by
  intro ε hε
  refine eventually_pair fun a b ha hb => ?_
  filter_upwards [ha.eventually hq,hb.eventually hq,
    (h a b ha hb).eventually_le_const (sq_pos_of_pos hε)] with n h₁ h₂ hn
  have hi := (h₂.comp_measurePreserving (hv _ _)).sub (h₁.comp_measurePreserving (hu _ _))
  apply L2Bound.of_integral_le _ hε.le
  · simpa only [← pow_mul,show 2*2 = (4:ℕ) from rfl] using hn
  · exact square_memLp hi

theorem CauchyDensity.product (hu : ∀ m n, MeasurePreserving (U m n) (ρ m n) (μ m))
    (hv : ∀ m n, MeasurePreserving (V m n) (ρ m n) (μ n))
    (hd : ∀ᶠ n in atTop, Measurable (p n) ∧ Measurable (q n) ∧
      L2Bound (μ n) (fun x => p n x ^ 2) A ∧ L2Bound (μ n) (fun x => q n x ^ 4) B)
    (hp : CauchyDensity ρ U V p) (hq : CauchyFourth ρ U V q) :
    CauchyDensity ρ U V (fun n x => p n x * q n x) := by
  intro ε hε
  let b (t : ℝ) := Real.sqrt (t * (Real.sqrt (A*B) + Real.sqrt (A*B))) + Real.sqrt (A*t)
  have ht : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [ContinuousWithinAt,b] using hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  obtain ⟨t,ht',hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually_le_const hε)).exists
  filter_upwards [hp t ht',hq t ht', hd] with m h₁ h₂ hm
  filter_upwards [h₁,h₂,hd] with n h₃ h₄ hn
  exact (l2_product_sub (hn.2.2.1.comp (hv m n)) (hm.2.2.1.comp (hu m n))
    (hn.2.2.2.comp (hv m n)) (hn.1.comp (hv m n).measurable)
    (hm.1.comp (hu m n).measurable) (hn.2.1.comp (hv m n).measurable)
    (hm.2.1.comp (hu m n).measurable) h₃ h₄).mono hb

end StressTensor.Local
end
