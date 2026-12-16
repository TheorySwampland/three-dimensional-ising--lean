module

public import UniqueCFT.Lattice.Strip.Window.GermActual
public import UniqueCFT.Lattice.Strip.Window.GermRecovery
public import UniqueCFT.Lattice.Strip.Window.JointPullback

/-! Approximate a bounded real measurement on one plane germ by
uniformly bounded functions of a moving finite spin pattern. A larger
record may be used whenever it contains the given pattern eventually. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki Filter MeasureTheory QFTModel.Ising3D
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {m : MeasurableSpace Ξ} [m₀ : MeasurableSpace Ξ]
    {μ : Measure Ω} {ρ : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    {ν : CriticalState} {σ : ℕ → Ω → SpinConfiguration} {X : Ω → Ξ}
    {hσ : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure}
    {hX : MeasurePreserving X μ ρ} {U V : ℕ → Finset PlaneSite}
    {f : Ξ → ℝ}

/-- Measurable and essentially bounded data suffice. The chosen finite
versions satisfy the bound even on zero-probability patterns. -/
theorem bounded_read (hm : m ≤ m₀)
    (hu : GermRecovery (Lp.compMeasurePreservingₗᵢ ℝ X hX) (lpMeas ℝ ℝ m 2 ρ)
      (fun n => recordSpace μ (measurable_read hσ U n)))
    (hle : ∀ᶠ n in atTop, U n ⊆ V n)
    (hf : Measurable[m] f) (hb : ∀ᵐ x ∂ρ, |f x| ≤ 1) :
    ∃ g : ∀ n, Pattern (V n) → ℝ, (∀ n w, |g n w| ≤ 1) ∧
      TendstoInMeasure μ (fun n ω => g n (read σ V n ω)) atTop (f ∘ X) := by
  let J := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ X hX
  let R := fun n => recordSpace μ (measurable_read hσ V n)
  have hm' : MemLp f 2 ρ :=
    MemLp.of_bound (hf.mono hm le_rfl).aestronglyMeasurable 1
      (hb.mono fun _ h => by rwa [Real.norm_eq_abs])
  let v := hm'.toLp f
  have hv : v ∈ lpMeas ℝ ℝ m 2 ρ :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hf.aestronglyMeasurable.congr hm'.coeFn_toLp.symm)
  have he : J v =ᵐ[μ] f ∘ X := (Lp.coeFn_compMeasurePreserving v hX).trans
    (hX.quasiMeasurePreserving.ae_eq_comp hm'.coeFn_toLp)
  have hb' : ∀ᵐ ω ∂μ, |J v ω| ≤ 1 := by
    filter_upwards [he, hX.quasiMeasurePreserving.ae hb] with ω h h'
    rw [h]
    exact h'
  have hr : GermRecovery J (lpMeas ℝ ℝ m 2 ρ) R :=
    hu.enlarge (hle.mono fun _ hi => read_mono (hσ := hσ) hi)
  choose g hg he' using fun n =>
    record_projection_bounded (measurable_read hσ V n) (J v) zero_le_one hb'
  exact ⟨g, hg, ((tendstoInMeasure_of_tendsto_Lp (hr v hv)).congr_left he').congr_right he⟩

variable {p : NormalizationTest} {a : ℕ → ℝ} {η : FieldLaw}
    {A : Set ℂ} {f₀ : TemperedField → ℝ}

theorem bounded_field_read (r : UniqueCFT.Transfer.Realization ν p a η)
    (hu : Limit r.measure (Coupling.limit_law η) (UniqueCFT.Transfer.germSpace η A) U)
    (hle : ∀ᶠ n in atTop, U n ⊆ V n)
    (hf : Measurable[Coupling.localGerm A] f₀) (hb : ∀ᵐ x ∂η.toMeasure, |f₀ x| ≤ 1) :
    ∃ g : ∀ n, Pattern (V n) → ℝ, (∀ n w, |g n w| ≤ 1) ∧
      TendstoInMeasure (Coupling.law η) (fun n ω => g n (read r.spin V n ω)) atTop (f₀ ∘ Prod.fst) :=
  bounded_read (hσ := r.measure) (hX := Coupling.limit_law η) (Coupling.localGerm_le A)
    (GermLimit.recovery (P := UniqueCFT.Transfer.germSpace η A) hu) hle hf hb

end UniqueCFT.StripWindow.Germ
end
