module

public import StressTensor.Local.Strong

/-! Moment interface for the same argument on several independent
Gaussian channels. The physical embeddings and the model masks need
not be the same in consecutive experiments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open Filter MeasureTheory UniqueCFT.Observation

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] [∀ n, TopologicalSpace (E n)]
    [∀ n, BorelSpace (E n)] {μ : ∀ n, Measure (E n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Z : ℕ → ℕ → Type*} [∀ m n, MeasurableSpace (Z m n)]
    {ρ : ∀ m n, Measure (Z m n)}
    {U : ∀ m n, Z m n → E m} {V : ∀ m n, Z m n → E n}
    {p d w S : ∀ n, E n → ℝ} {K A B C : ℝ}

theorem lower_square (hc : ∀ n, Continuous (d n))
    (hd : ∀ᶠ n in atTop, L2Bound (μ n) (fun x => d n x ^ 8) A) :
    ∀ᶠ n in atTop, L2Bound (μ n) (fun x => d n x ^ 2) (Real.sqrt (Real.sqrt A)) := by
  filter_upwards [hd] with n hn
  have hm := (hc n).measurable
  apply l2_half _ (hm.pow_const 2)
  apply l2_half _ ((hm.pow_const 2).pow_const 2)
  simp only [← pow_mul]
  exact hn

theorem ensemble_bounds (hK : 0 < K)
    (hp : ∀ n, Continuous (p n)) (hp' : ∀ n x, 0 < p n x)
    (hd : ∀ n, Continuous (d n)) (hw : ∀ n, Continuous (w n))
    (ht : ∀ᶠ n in atTop, MemLp (p n) 2 (μ n))
    (hi : ∀ᶠ n in atTop, L2Bound (μ n) (fun x => (p n x ^ 4)⁻¹) C)
    (ha : ∀ᶠ n in atTop, L2Bound (μ n) (fun x => d n x ^ 8) A)
    (hb : ∀ᶠ n in atTop, L2Bound (μ n) (fun x => w n x ^ 4) B)
    (hs : ∀ᶠ n in atTop, L2Bound (μ n) (S n) K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, Continuous (p n) ∧ (∀ x, 0 < p n x) ∧
      Continuous (fun x => d n x * w n x) ∧ MemLp (p n) 2 (μ n) ∧
      MemLp (fun x => d n x * w n x) 2 (μ n) ∧ L2Bound (μ n) (S n) D ∧
      L2Bound (μ n) (fun x => (d n x * w n x)^2 / p n x) D := by
  refine ⟨max K (Real.sqrt (B * Real.sqrt (A*C))), hK.trans_le (le_max_left ..),?_⟩
  filter_upwards [ha,hb,hi,lower_square hd ha,ht,hs] with n hn hu hv hz hp₂ hs'
  have md := (hd n).measurable
  have mw := (hw n).measurable
  have he : L2Bound (μ n) (fun x => w n x ^ 2) (Real.sqrt B) := by
    apply l2_half _ (mw.pow_const 2)
    simp only [← pow_mul]
    exact hu
  exact ⟨hp n,hp' n,(hd n).mul (hw n),hp₂,
    (l2_product hz he md mw).memLp, hs'.mono (le_max_left ..),
    (l2_ratio hn hu hv md mw (hp n).measurable).mono (le_max_right ..)⟩

theorem ensemble_cauchy (hu : ∀ m n, MeasurePreserving (U m n) (ρ m n) (μ m))
    (hv : ∀ m n, MeasurePreserving (V m n) (ρ m n) (μ n))
    (hd : ∀ n, Continuous (d n)) (hw : ∀ n, Continuous (w n))
    (ha : ∀ᶠ n in atTop, L2Bound (μ n) (fun x => d n x ^ 8) A)
    (hb : ∀ᶠ n in atTop, L2Bound (μ n) (fun x => w n x ^ 4) B)
    (hc : CauchyDensity ρ U V d) (ht : CauchyFourth ρ U V w) :
    CauchyDensity ρ U V (fun n x => d n x * w n x) :=
  CauchyDensity.product hu hv (((lower_square hd ha).and hb).mono
    fun n hn => ⟨(hd n).measurable,(hw n).measurable,hn⟩) hc ht

end StressTensor.Local
end
