module

public import UniqueCFT.Observation.Entropy.Deformation
public import UniqueCFT.Observation.FiniteDifference.Limit

/-! Move the log estimates from the original spin and noise sample to
the distribution of its report. This uses the full visible mask for the
base input and also admits an independent realization of the other law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- Descend an L² bound along a map with the specified image law. -/
theorem L2Bound.of_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {Γ : Measure Y} {T : X → Y} {f : Y → ℝ} {B : ℝ}
    (h : L2Bound μ (f ∘ T) B) (ht : MeasurePreserving T μ Γ) (hf : AEMeasurable f Γ) :
    L2Bound Γ f B := by
  have hi : MemLp f 2 Γ := by
    rw [← ht.map_eq, memLp_map_measure_iff (ht.map_eq.symm ▸ hf.aestronglyMeasurable)
      ht.aemeasurable]
    exact h.memLp
  refine ⟨hi, ?_⟩
  rw [Lp.norm_toLp, ← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable ht,
    ← Lp.norm_toLp _ h.memLp]
  exact h.norm_le

variable {ι : Type*} {Ω X : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)] [∀ i, MeasurableSpace (X i)]
  {l : Filter ι} {μ : ∀ i, Measure (Ω i)} {Γ : ∀ i, Measure (X i)}
  {Y : ∀ i, Ω i → X i} {u v g : ∀ i, X i → ℝ} {B C c₀ : ℝ}
  {s : Scale} {b : Point 2} {ℓ : ∀ i, Point 2 → Ω i → ℝ}

theorem LimL2Bound.of_comp {f : ∀ i, X i → ℝ}
    (h : LimL2Bound l μ (fun i => f i ∘ Y i) B)
    (ht : ∀ᶠ i in l, MeasurePreserving (Y i) (μ i) (Γ i))
    (hf : ∀ᶠ i in l, AEMeasurable (f i) (Γ i)) :
    LimL2Bound l Γ f B := by
  intro E he
  filter_upwards [h E he, ht, hf] with i hi hj hk
  exact hi.of_comp hj hk

/-- The comparison at zero and at the signed deformation parameter
uses only the increment, so any common exterior log term cancels. -/
theorem LimLogDeformation.report_bound
    (hd : LimLogDeformation l μ ℓ (C * s.N ^ 4 * s.L) (c₀ / s.L) (1 - s.δ))
    (hc : 2 * (s.h * s.L) ≤ c₀) (hb : sqLength b = s.h ^ 2) (hB : C ≤ B)
    (hu : ∀ᶠ i in l, IsDensity (Γ i) (u i)) (hv : ∀ᶠ i in l, IsDensity (Γ i) (v i))
    (hY : ∀ᶠ i in l, MeasurePreserving (Y i) (μ i) (densityMeasure (Γ i) (g i)))
    (he : ∀ᶠ i in l, ℓ i b - ℓ i 0 =ᵐ[μ i]
      fun x => Real.log (v i (Y i x)) - Real.log (u i (Y i x))) :
    LimL2Bound l (fun i => densityMeasure (Γ i) (g i))
      (fun i x => Real.log (v i x) - Real.log (u i x))
      (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) := by
  have hr := Tiling.MaskedLog.parameter_mem_ball hc hb
  have h₀ : radius (0 : Point 2) ≤ c₀ / s.L := by
    have hpos : 0 ≤ c₀ / s.L := (Real.sqrt_nonneg _).trans hr
    simpa [radius] using hpos
  have hd' := hd b 0 hr h₀
  have hbr : radius b = s.h :=
    (sq_eq_sq₀ (Real.sqrt_nonneg _) s.hh.le).mp ((radius_sq b).trans hb)
  rw [sub_zero, hbr] at hd'
  apply LimL2Bound.of_comp _ hY
  · filter_upwards [hu, hv] with i hui hvi
    exact (hvi.integrable.aemeasurable.log.sub hui.integrable.aemeasurable.log).mono_ac
      (withDensity_absolutelyContinuous _ _)
  · refine (hd'.congr he).mono ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) s.L_pos.le)
      (Real.rpow_nonneg s.hh.le _)

/-- Dual-input comparison directly on the report space. A different
patch decomposition is permitted under each of the two input laws. -/
theorem LimLogSquareBound.of_full_patches {k : ℕ} {κ A : ℝ}
    (P : ∀ i, Point 2 → X i → ℝ)
    (hP₀ : ∀ᶠ i in l, P i 0 = u i) (hP : ∀ᶠ i in l, P i b = v i)
    (hb : sqLength b = s.h ^ 2) (hA : 0 ≤ A) (hB : C * A ≤ B) (hL : layerRadius k = s.L)
    (hs : 4 * (s.h * s.L) * s.N ≤ κ)
    (hpatch : ∀ w ∈ ({u, v} : Set (∀ i, X i → ℝ)), FullLogPatches s k l
      (fun i => densityMeasure (Γ i) (w i)) (fun i a x => Real.log (P i a x)) C A κ) :
    LimLogSquareBound l Γ u v (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) := by
  have hr := Tiling.MaskedLog.parameter_mem_ball (le_refl (2 * (s.h * s.L))) hb
  have h₀ : radius (0 : Point 2) ≤ 2 * (s.h * s.L) / s.L := by
    have hpos : 0 ≤ 2 * (s.h * s.L) / s.L := (Real.sqrt_nonneg _).trans hr
    simpa [radius] using hpos
  have hbr : radius b = s.h :=
    (sq_eq_sq₀ (Real.sqrt_nonneg _) s.hh.le).mp ((radius_sq b).trans hb)
  have hbound (w) (hw : w ∈ ({u, v} : Set (∀ i, X i → ℝ))) :
      LimL2Bound l (fun i => densityMeasure (Γ i) (w i))
        (fun i x => Real.log (v i x) - Real.log (u i x))
        (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) := by
    have hd := (hpatch w hw).deformation hA hB hL hs b 0 hr h₀
    rw [sub_zero, hbr] at hd
    apply hd.congr
    filter_upwards [hP₀, hP] with i hi hj
    rw [hi, hj]
    exact Filter.EventuallyEq.rfl
  exact ⟨hbound u (by simp), hbound v (by simp)⟩

namespace Tiling.MaskedLog

variable {N M K : ℕ} {D : ∀ i, MaskedLog N M K (Ω i)}

/-- The base law's unmasked estimate is already included among the
hypotheses used for local replacement. -/
theorem Deformation.report_bound (hd : Deformation s l μ D C c₀)
    (hN : 0 < N) (hc : 2 * (s.h * s.L) ≤ c₀) (hb : sqLength b = s.h ^ 2) (hB : C ≤ B)
    (hu : ∀ᶠ i in l, IsDensity (Γ i) (u i)) (hv : ∀ᶠ i in l, IsDensity (Γ i) (v i))
    (hY : ∀ᶠ i in l, MeasurePreserving (Y i) (μ i) (densityMeasure (Γ i) (g i)))
    (he : ∀ᶠ i in l, (D i).full (cube (2 ^ K)) b - (D i).full (cube (2 ^ K)) 0 =ᵐ[μ i]
      fun x => Real.log (v i (Y i x)) - Real.log (u i (Y i x))) :
    LimL2Bound l (fun i => densityMeasure (Γ i) (g i))
      (fun i x => Real.log (v i x) - Real.log (u i x))
      (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) := by
  have hf := hd.full Finset.univ
  rw [gridMask_univ hN] at hf
  exact hf.report_bound hc hb hB hu hv hY he

end Tiling.MaskedLog
end UniqueCFT.Observation
end
