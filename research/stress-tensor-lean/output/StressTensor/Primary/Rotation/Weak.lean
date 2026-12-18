module

public import StressTensor.Local.Smooth
import UniqueCFT.Observation.Entropy.Sum

/-! A convergent reading must vanish if its Fourier tests still
converge to zero after arbitrary selection of indices. This uses the
moving-space convergence criteria without a second approximation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory StressTensor.Local
open scoped Topology

open UniqueCFT.Observation ProbabilityTheory
open scoped RealInnerProductSpace

section Transfer

private theorem zero_of_cut {u : ℕ → ℝ}
    (h : ∀ b : ℕ → Bool, ∃ l : ℝ,
      Tendsto (fun n => if b n then u n else 0) atTop (𝓝 l)) :
    Tendsto u atTop (𝓝 0) := by
  obtain ⟨l,hl⟩ := h (fun _ => true)
  have hu : Tendsto u atTop (𝓝 l) := by simpa using hl
  obtain ⟨v,hv⟩ := h (fun n => decide (Even n))
  have hev : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  have hod : Tendsto (fun n : ℕ => n+n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) hev
  have hv' := hv.comp hev
  have hv'' := hv.comp hod
  have he : l = v := tendsto_nhds_unique (hu.comp hev) (hv'.congr fun n => by
    simp [show Even (n+n) from ⟨n,rfl⟩])
  have ho : v = 0 := tendsto_nhds_unique (hv''.congr (f₂ := fun _ => (0:ℝ))
    (fun n => by simp [show ¬ Even (n+n+1) from by rintro ⟨k,hk⟩; omega])) tendsto_const_nhds
  rwa [← ho,← he]

private theorem cut_zero {u : ℕ → ℝ}
    (h : Tendsto u atTop (𝓝 0)) (b : ℕ → Bool) :
    Tendsto (fun n => if b n then u n else 0) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with n hn
  split
  · exact hn
  simpa

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] [∀ n, FiniteDimensional ℝ (E n)]
    [∀ n, MeasurableSpace (E n)] [∀ n, BorelSpace (E n)]
    {Z : ℕ → ℕ → Type*} [∀ m n, MeasurableSpace (Z m n)]
    {P : ∀ n, Measure (E n)} {ρ : ∀ m n, Measure (Z m n)}
    {U : ∀ m n, Z m n → E m} {V : ∀ m n, Z m n → E n}
    {p q S : ∀ n, E n → ℝ} {B C : ℝ}

theorem weak_zero
    (hu : ∀ m n, MeasurePreserving (U m n) (ρ m n) (P m))
    (hv : ∀ m n, MeasurePreserving (V m n) (ρ m n) (P n))
    (hB : 0 < B)
    (hb : ∀ᶠ n in atTop, Continuous (p n) ∧ (∀ x, 0 < p n x) ∧ Continuous (q n) ∧
      MemLp (p n) 2 (P n) ∧ MemLp (q n) 2 (P n) ∧
      L2Bound (P n) (S n) B ∧ L2Bound (P n) (fun x => q n x ^ 2 / p n x) B)
    (hp : CauchyDensity ρ U V p) (hq : CauchyDensity ρ U V q)
    (hw : ∀ m (v : E m) (a : ℝ), Tendsto
      (fun n => ∫ z, (S n (V m n z) * p n (V m n z)) *
        Real.cos (⟪U m n z,v⟫ + a) ∂ρ m n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, S n y * q n y ∂P n) atTop (𝓝 0) := by
  apply zero_of_cut
  intro b
  let W (n : ℕ) : E n → ℝ := if b n then S n else 0
  have hn : ∀ᶠ n in atTop, Continuous (p n) ∧ (∀ x, 0 < p n x) ∧ Continuous (q n) ∧
      MemLp (p n) 2 (P n) ∧ MemLp (q n) 2 (P n) ∧
      L2Bound (P n) (W n) B ∧ L2Bound (P n) (fun x => q n x ^ 2 / p n x) B := by
    filter_upwards [hb] with n h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
    refine ⟨h1,h2,h3,h4,h5,?_,h7⟩
    unfold W
    split
    · exact h6
    exact (L2Bound.zero _).mono hB.le
  have htest (m : ℕ) (v : E m) (a : ℝ) : ∃ l, Tendsto
      (fun n => ∫ z, (W n (V m n z) * p n (V m n z)) *
        Real.cos (⟪U m n z,v⟫ + a) ∂ρ m n) atTop (𝓝 l) := by
    refine ⟨0,(cut_zero (hw m v a) b).congr ?_⟩
    intro n
    cases he : b n <;> simp [W,he]
  obtain ⟨l,hl⟩ := weak_limit hu hv hB hn hp hq htest
  refine ⟨l,hl.congr ?_⟩
  intro n
  cases he : b n <;> simp [W,he]

theorem mode_zero_of_samples {v : ∀ n, E n} {I : Type*} (u : I → ∀ n, E n)
    (a : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ᶠ n in atTop, IsDensity (stdGaussian (E n)) (p n) ∧
      L2Bound (stdGaussian (E n)) (p n) C ∧
      L2Bound (densityMeasure (stdGaussian (E n)) (p n)) (S n) B)
    (hs : ∀ i, Tendsto (fun n =>
      mode (densityMeasure (stdGaussian (E n)) (p n)) (S n) a (u i n)) atTop (𝓝 0))
    (hd : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ᶠ n in atTop, dist (v n) (u i n) ≤ ε) :
    Tendsto (fun n =>
      mode (densityMeasure (stdGaussian (E n)) (p n)) (S n) a (v n)) atTop (𝓝 0) := by
  apply zero_of_cut
  intro b
  let W (n : ℕ) : E n → ℝ := if b n then S n else 0
  have hn : ∀ᶠ n in atTop, IsDensity (stdGaussian (E n)) (p n) ∧
      L2Bound (stdGaussian (E n)) (p n) C ∧
      L2Bound (densityMeasure (stdGaussian (E n)) (p n)) (W n) B := by
    filter_upwards [hb] with n h
    refine ⟨h.1,h.2.1,?_⟩
    unfold W
    split
    · exact h.2.2
    exact (L2Bound.zero _).mono hB
  have htest (i : I) : ∃ l, Tendsto (fun n =>
      mode (densityMeasure (stdGaussian (E n)) (p n)) (W n) a (u i n)) atTop (𝓝 l) := by
    refine ⟨0,(cut_zero (hs i) b).congr ?_⟩
    intro n
    cases he : b n <;> simp [W,he,mode]
  obtain ⟨l,hl⟩ := mode_limit_of_samples u a hB hC hn htest hd
  refine ⟨l,hl.congr ?_⟩
  intro n
  cases he : b n <;> simp [W,he,mode]

end Transfer

end StressTensor.Primary.Rotation
end
