module

public import StressTensor.Local.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Criterion for convergence of a masked, magnetically weighted reading.
The target sequence may use a different report space at every index. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory UniqueCFT.Observation
open scoped Topology RealInnerProductSpace

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    {Z : ℕ → ℕ → Type*} [∀ m n, MeasurableSpace (Z m n)]
    {μ : ∀ n, Measure (E n)} {ρ : ∀ m n, Measure (Z m n)}
    {U : ∀ m n, Z m n → E m} {V : ∀ m n, Z m n → E n}
    {p q S : ∀ n, E n → ℝ} {A : ℝ}

/-- Uniform strong approximation on a common reference space. -/
def CauchyDensity {E : ℕ → Type*} (ρ : ∀ m n, Measure (Z m n))
    (U : ∀ m n, Z m n → E m) (V : ∀ m n, Z m n → E n)
    (p : ∀ n, E n → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, ∀ᶠ n in atTop,
    L2Bound (ρ m n) (fun z => p n (V m n z) - p m (U m n z)) η

/-- No moment of a derivative of order higher than one is used. -/
theorem weak_limit
    (hu : ∀ m n, MeasurePreserving (U m n) (ρ m n) (μ m))
    (hv : ∀ m n, MeasurePreserving (V m n) (ρ m n) (μ n))
    (hA : 0 < A)
    (hb : ∀ᶠ n in atTop, Continuous (p n) ∧ (∀ x, 0 < p n x) ∧ Continuous (q n) ∧
      MemLp (p n) 2 (μ n) ∧ MemLp (q n) 2 (μ n) ∧
      L2Bound (μ n) (S n) A ∧ L2Bound (μ n) (fun x => q n x ^ 2 / p n x) A)
    (hp : CauchyDensity ρ U V p) (hq : CauchyDensity ρ U V q)
    (hw : ∀ m (v : E m) (a : ℝ), ∃ l : ℝ, Tendsto
      (fun n => ∫ z, (S n (V m n z) * p n (V m n z)) *
        Real.cos (⟪U m n z,v⟫ + a) ∂ρ m n) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n => ∫ y, S n y * q n y ∂μ n) atTop (𝓝 l) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε / (16*A)
  let B := A / δ
  have hδ : 0 < δ := by unfold δ; positivity
  have hB : 0 < B := by unfold B; positivity
  have hB' : 0 < B+1 := by positivity
  obtain ⟨m,⟨hpc,hpos,hqc,hp₂,_,_,hr⟩,hP,hQ⟩ :=
    (hb.and ((hp (δ/(B+1)) (by positivity)).and (hq δ hδ))).exists
  obtain ⟨g,hg,hgB,hg₂⟩ := Harmonic.fit_ratio hp₂ hpc hpos hqc hr hB hδ
  let Y (n : ℕ) (z : Z m n) := S n (V m n z) * p n (V m n z)
  have hy : ∀ᶠ n in atTop, Integrable (Y n) (ρ m n) := by
    filter_upwards [hb] with n hn
    obtain ⟨_,_,_,hpn,_,hsn,_⟩ := hn
    exact ((hsn.comp (hv m n)).memLp.integrable_mul
      (hpn.comp_measurePreserving (hv m n)))
  obtain ⟨l,hl⟩ := harmonic_limit (ρ m) (U m) Y (fun n => (hu m n).measurable) hy (hw m) hg
  have hnear : ∀ᶠ n in atTop, |(∫ y, S n y * q n y ∂μ n) - l| < ε/2 := by
    filter_upwards [hb,hP,hQ,(Metric.tendsto_nhds.mp hl) (ε/4) (by positivity)] with n hn hp' hq' he
    obtain ⟨_,_,_,hpn,hqn,hsn,_⟩ := hn
    rw [Real.dist_eq] at he
    have hc := compare_pair (hu m n) (hv m n) hpn hqn hsn hp' hq'
      hg.continuous.measurable hB'.le hgB hg₂
    have ha : A * (δ + (B⁻¹ * A + δ) + (B+1) * (δ/(B+1))) = ε/4 := by
      rw [mul_div_cancel₀ _ hB'.ne', show B⁻¹ * A = δ by unfold B; field_simp]
      unfold δ
      field_simp
      ring
    rw [ha] at hc
    simp only [Y, mul_assoc] at he
    exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt hc he).trans_eq (by ring))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hnear
  refine ⟨N, fun a ha b hb' => ?_⟩
  rw [Real.dist_eq]
  have ha' := hN a ha
  have hb'' := hN b hb'
  rw [abs_sub_comm] at hb''
  exact (abs_sub_le _ l _).trans_lt ((add_lt_add ha' hb'').trans_eq (by ring))

end StressTensor.Local
end
