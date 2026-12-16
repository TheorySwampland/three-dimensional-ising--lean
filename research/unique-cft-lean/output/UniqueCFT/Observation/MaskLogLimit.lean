module

public import UniqueCFT.Observation.MaskLog

/-! From single-sign screening and the two parameter deformation bounds
to the simultaneous replacement hypotheses on a fixed dyadic grid. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {μ : ∀ i, Measure (Ω i)} {B : ℝ}

theorem LimAbsMoment.congr {X Y : ∀ i, Ω i → ℝ} (h : LimAbsMoment l μ X B)
    (he : ∀ᶠ i in l, X i =ᵐ[μ i] Y i) : LimAbsMoment l μ Y B := by
  intro A ha
  filter_upwards [h A ha, he] with i hi ei
  have hm : (fun x => |X i x|) =ᵐ[μ i] fun x => |Y i x| :=
    ei.mono fun _ hx => congrArg abs hx
  exact ⟨hi.1.congr ei, (integral_congr_ae hm).symm.le.trans hi.2⟩

theorem LimL2Bound.eventually_memLp {X : ∀ i, Ω i → ℝ} (h : LimL2Bound l μ X B) :
    ∀ᶠ i in l, MemLp (X i) 2 (μ i) :=
  (h _ (lt_add_one B)).mono fun _ hi => hi.memLp

namespace Tiling.MaskedLog

variable {N M K : ℕ} {s : Scale} {D : ∀ i, MaskedLog N M K (Ω i)}
    {b : Point 2} {C c₀ J : ℝ}

/-- Add the screening costs for the two signs at the same cell and mask.
No new observation model or common microscopic threshold is assumed. -/
theorem Screening.contrast (hN : 0 < N) (hp : Screening s l μ D b J)
    (hn : Screening s l μ D (-b) J) (hJ : 2 * J ≤ B)
    (p : ↥(grid N K)) (hpf : p.val ∉ frozen N M K) (S : Finset ↥(grid N K)) (hs : p ∉ S) :
    let A := (gridMask N M K).cell p
    let E := (gridMask N M K).region S
    LimAbsMoment l μ (fun i => MaskedContrast.change ((D i).contrast b).full A E -
      MaskedContrast.change (((D i).contrast b).localized p) A E) (B * s.M ^ (-(s.j : ℝ))) := by
  have hdis := gridMask_disjoint hN hpf hs
  have h := (hp p hpf S hdis).sub (hn p hpf S hdis)
  refine (h.congr (Eventually.of_forall fun i =>
    Filter.EventuallyEq.of_eq ((D i).screeningError_sub b p hpf _))).mono ?_
  rw [← add_mul, ← two_mul]
  exact mul_le_mul_of_nonneg_right hJ (Real.rpow_nonneg s.M_pos.le _)

/-- Replacement in the original microscopic coupling. Only the two
individual screening bounds and the deterministic-mask deformation
estimates remain as likelihood inputs. -/
theorem Deformation.replacement [∀ i, IsProbabilityMeasure (μ i)]
    (hd : Deformation s l μ D C c₀) (hN : s.N = N) (hL : layerRadius K = s.L)
    (hsmall : s.h * s.L ≤ 1 / 8) (hc : 2 * (s.h * s.L) ≤ c₀)
    (hδ : s.δ ≤ 1) (hC : 0 ≤ C) (hB : 4 * C * (3 : ℝ) ^ (1 - s.δ) ≤ B)
    (hb : sqLength b = s.h ^ 2) (hJ : 2 * J ≤ B)
    (hp : Screening s l μ D b J) (hn : Screening s l μ D (-b) J) :
    MaskedContrast.LimReplacement s l μ (fun i => (D i).contrast b) B := by
  have hN' : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  refine ⟨?_, ?_, ?_, Screening.contrast hN' hp hn hJ, ?_⟩
  · intro S
    exact (hd.full S b (-b) (parameter_mem_ball hc hb)
      (parameter_mem_ball hc hb')).eventually_memLp
  · intro p S
    by_cases hf : p.val ∈ frozen N M K
    · simp only [contrast, ite_eq_left hf]
      exact Eventually.of_forall fun _ => MemLp.zero
    simp_rw [localized_eq _ _ hf]
    exact (hd.chart p hf S _ _ (parameters_in_ball hN hL hsmall hc hb p).1
      (parameters_in_ball hN hL hsmall hc hb' p).1).eventually_memLp
  · intro p S
    by_cases hf : p.val ∈ frozen N M K
    · simp only [contrast, ite_eq_left hf]
      exact Eventually.of_forall fun _ => MemLp.zero
    exact (hd.masked hN hL hsmall hc le_rfl hb p hf S).eventually_memLp
  · intro p hf S
    simp_rw [localized_eq _ _ hf, corrected_eq _ _ hf]
    exact (lim_contrast_correction hN hL hsmall hc hδ hC hB hb p (hd.chart p hf S)).limAbsMoment

end Tiling.MaskedLog

end UniqueCFT.Observation
end
