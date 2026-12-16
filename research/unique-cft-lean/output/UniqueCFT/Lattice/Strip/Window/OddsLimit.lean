module

public import UniqueCFT.Lattice.Strip.Window.OddsKernel
public import UniqueCFT.Lattice.Transfer.Diagonal

/-! Positive limiting densities on a single coupled copy of the
critical time-zero plane. The separator used by the transfer theorem
already supplies the uniform bound needed to pass strict positivity
to the limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Transfer

/-- Regard a planar sequence of records as records of the full spin field. -/
abbrev lifted (A : ℕ → Finset PlaneSite) (n : ℕ) : Finset Site :=
  (A n).image planeEmbed

variable {A B : ℕ → Finset PlaneSite} {ν : CriticalState}

/-- The separating shells also work after conditioning on any third
planar record, including a record that varies with the mesh. -/
theorem eventual_ratio_bounds (ν : CriticalState) (g : CubicSeparation (lifted A) (lifted B)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ E x,
      1 ≤ C * ratio (planeLaw ν) (A n) E (B n) x ∧ ratio (planeLaw ν) (A n) E (B n) x ≤ C := by
  obtain ⟨d, C, _, hC, hc⟩ := exists_ratio_lattice ν g.ratio g.ratio_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [g.diverges.eventually (eventually_ge_atTop d), g.geometry] with n hd hn
  have hi (i : PlaneSite) (hi : i ∈ A n) :=
    hn.2.1 (planeEmbed i) (Finset.mem_image_of_mem planeEmbed hi)
  apply hc (g.center n) (g.gap n) hd (A n) (B n)
  · exact fun i h => (Nat.le_add_right _ _).trans ((hi i h).trans hn.1)
  · intro i h j hj
    have h₁ := hi i h
    have h₂ := hn.2.2 (planeEmbed j) (Finset.mem_image_of_mem planeEmbed hj)
    have h₃ := IsingI.Harnack.radius_triangle (planeEmbed j) (planeEmbed i) (g.center n)
    omega

theorem eventual_kernel_bounds (ν : CriticalState) (g : CubicSeparation (lifted A) (lifted B)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, ∀ x,
      1 ≤ C * kernel (planeLaw ν) (A n) (B n) x ∧ kernel (planeLaw ν) (A n) (B n) x ≤ C := by
  obtain ⟨C, hC, h⟩ := eventual_ratio_bounds ν g
  refine ⟨C, hC, h.mono ?_⟩
  intro n hn x
  rw [← ratio_empty]
  exact hn ∅ x

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : ℕ → Ω → SpinConfiguration}

/-- Uniform likelihood bounds are inherited by a limit in measure. -/
theorem limit_bounds {f : ℕ → Ω → ℝ} {k : Ω → ℝ} {C : ℝ}
    (hf : TendstoInMeasure μ f atTop k)
    (hb : ∀ᶠ n in atTop, ∀ ω, 1 ≤ C * f n ω ∧ f n ω ≤ C) :
    ∀ᵐ ω ∂μ, 1 ≤ C * k ω ∧ k ω ≤ C := by
  obtain ⟨s, hs, h⟩ := hf.exists_seq_tendsto_ae
  have hb' := hs.tendsto_atTop.eventually hb
  filter_upwards [h] with ω hω
  exact ⟨ge_of_tendsto (hω.const_mul C) (hb'.mono fun _ hn => (hn ω).1),
    le_of_tendsto hω (hb'.mono fun _ hn => (hn ω).2)⟩

variable [IsProbabilityMeasure μ]

theorem exists_kernel_limit_bounded
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    {g : CubicSeparation (lifted A) (lifted B)} (h : TestsVanish g (Copies.product hσ)) :
    ∃ (C : ℝ) (k : Lp ℝ 2 μ), 1 ≤ C ∧
      TendstoInMeasure μ (fun n ω => kernel (planeLaw ν) (A n) (B n)
        (planeRead (σ n ω))) atTop k ∧
      ∀ᵐ ω ∂μ, 1 ≤ C * k ω ∧ k ω ≤ C := by
  obtain ⟨C, hC, hb⟩ := eventual_kernel_bounds ν g
  obtain ⟨v, _, hv⟩ := TestsVanish.same_limit hσ h
  have ht : TendstoInMeasure μ (fun n ω => kernel (planeLaw ν) (A n) (B n)
      (planeRead (σ n ω))) atTop v :=
    hv.congr_left fun n => Eventually.of_forall fun ω =>
      (kernel_planeRead ν (A n) (B n) (σ n ω)).symm
  exact ⟨C, v, hC, ht, limit_bounds ht (hb.mono fun _ hn ω => hn (planeRead (σ _ ω)))⟩

theorem exists_kernel_limit
    (hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure)
    {g : CubicSeparation (lifted A) (lifted B)} (h : TestsVanish g (Copies.product hσ)) :
    ∃ k : Ω → ℝ,
      TendstoInMeasure μ (fun n ω => kernel (planeLaw ν) (A n) (B n)
        (planeRead (σ n ω))) atTop k ∧ ∀ᵐ ω ∂μ, 0 < k ω := by
  obtain ⟨C, k, hC, ht, hk⟩ := exists_kernel_limit_bounded hσ h
  exact ⟨k, ht, hk.mono fun _ he => pos_of_mul_pos_right
    (zero_lt_one.trans_le he.1) (zero_le_one.trans hC)⟩

end UniqueCFT.StripWindow.Likelihood
end
