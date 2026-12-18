module

public import StressTensor.Local.Strong
import Mathlib.Tactic.Positivity

/-! Density comparisons for two physically distinct sensor layouts.
All observations are read from common finite Gaussian spaces, which
may change when either mesh changes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory UniqueCFT.Observation
open scoped Topology

variable {E F : ℕ → Type*} {Z : ℕ → ℕ → Type*} [∀ m n, MeasurableSpace (Z m n)]
    {ρ : ∀ m n, Measure (Z m n)} {U : ∀ m n, Z m n → E m} {V : ∀ m n, Z m n → F n}
    {p q : ∀ n, E n → ℝ} {p' q' : ∀ n, F n → ℝ}

def CrossDensity (ρ : ∀ m n, Measure (Z m n)) (U : ∀ m n, Z m n → E m)
    (V : ∀ m n, Z m n → F n) (p : ∀ n, E n → ℝ) (p' : ∀ n, F n → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    L2Bound (ρ m n) (fun z => p' n (V m n z) - p m (U m n z)) η

def CrossFourth (ρ : ∀ m n, Measure (Z m n)) (U : ∀ m n, Z m n → E m)
    (V : ∀ m n, Z m n → F n) (q : ∀ n, E n → ℝ) (q' : ∀ n, F n → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    L2Bound (ρ m n) (fun z => (q' n (V m n z) - q m (U m n z))^2) η

theorem CrossDensity.of_pair
    (h : ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
      LimL2Bound atTop (fun n => ρ (a n) (b n)) (fun n z =>
        p' (b n) (V (a n) (b n) z) - p (a n) (U (a n) (b n) z)) 0) :
    CrossDensity ρ U V p p' :=
  fun ε hε => eventually_pair fun a b ha hb => h a b ha hb ε hε

variable [∀ n, MeasurableSpace (E n)] [∀ n, MeasurableSpace (F n)]
    {μ : ∀ n, Measure (E n)} {ν : ∀ n, Measure (F n)} {A A' B : ℝ}

theorem CrossFourth.of_pair (hu : ∀ m n, MeasurePreserving (U m n) (ρ m n) (μ m))
    (hv : ∀ m n, MeasurePreserving (V m n) (ρ m n) (ν n))
    (hq : ∀ᶠ n in atTop, MemLp (q n) 4 (μ n))
    (hq' : ∀ᶠ n in atTop, MemLp (q' n) 4 (ν n))
    (h : ∀ a b : ℕ → ℕ, Tendsto a atTop atTop → Tendsto b atTop atTop →
      Tendsto (fun n => ∫ z, (q' (b n) (V (a n) (b n) z) -
        q (a n) (U (a n) (b n) z)) ^ 4 ∂ρ (a n) (b n)) atTop (𝓝 0)) :
    CrossFourth ρ U V q q' := by
  intro ε hε
  refine eventually_pair fun a b ha hb => ?_
  filter_upwards [ha.eventually hq,hb.eventually hq',
    (h a b ha hb).eventually_le_const (sq_pos_of_pos hε)] with n h₁ h₂ hn
  have hi := (h₂.comp_measurePreserving (hv _ _)).sub (h₁.comp_measurePreserving (hu _ _))
  apply L2Bound.of_integral_le _ hε.le
  · simpa only [← pow_mul,show 2*2 = (4:ℕ) from rfl] using hn
  · exact square_memLp hi

theorem CrossDensity.product (hu : ∀ m n, MeasurePreserving (U m n) (ρ m n) (μ m))
    (hv : ∀ m n, MeasurePreserving (V m n) (ρ m n) (ν n))
    (hd : ∀ᶠ n in atTop, Measurable (p n) ∧ Measurable (q n) ∧
      L2Bound (μ n) (fun x => p n x ^ 2) A)
    (hd' : ∀ᶠ n in atTop, Measurable (p' n) ∧ Measurable (q' n) ∧
      L2Bound (ν n) (fun x => p' n x ^ 2) A' ∧ L2Bound (ν n) (fun x => q' n x ^ 4) B)
    (hp : CrossDensity ρ U V p p') (hq : CrossFourth ρ U V q q') :
    CrossDensity ρ U V (fun n x => p n x * q n x) (fun n x => p' n x * q' n x) := by
  intro ε hε
  let K := max A A'
  let b (t : ℝ) := Real.sqrt (t * (Real.sqrt (K*B) + Real.sqrt (K*B))) + Real.sqrt (K*t)
  have ht : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous b := by unfold b; fun_prop
    simpa [ContinuousWithinAt,b] using hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  obtain ⟨t,ht',hb⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually_le_const hε)).exists
  filter_upwards [hp t ht',hq t ht',hd] with m h₁ h₂ hm
  filter_upwards [h₁,h₂,hd'] with n h₃ h₄ hn
  exact (l2_product_sub ((hn.2.2.1.comp (hv m n)).mono (le_max_right A A'))
    ((hm.2.2.comp (hu m n)).mono (le_max_left A A')) (hn.2.2.2.comp (hv m n))
    (hn.1.comp (hv m n).measurable) (hm.1.comp (hu m n).measurable)
    (hn.2.1.comp (hv m n).measurable) (hm.2.1.comp (hu m n).measurable) h₃ h₄).mono hb

end StressTensor.Local
end
