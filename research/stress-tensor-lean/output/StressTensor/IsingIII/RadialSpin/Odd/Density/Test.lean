module

public import StressTensor.KernelScale.Basic
import StressTensor.Detect.Power
import Mathlib.Tactic.Linarith

/-! Separated magnetic tests detect every local record on an open set.
Translate the compact support into positive time before ordering it.
This leaves the open set free of any reflection constraint. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd.Density

open MeasureTheory UniqueCFT.Coupling UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    {U : Set (Point 2)} {F : Ambient μ}

include hμ

theorem detect_tests (hU : IsOpen U) (hF : F ∈ localSpace μ U) (hn : F ≠ 0) :
    ∃ (n : ℕ) (f : Fin n → RealTest), (∀ i, HasCompactSupport ⇑(f i)) ∧
      (∀ i, tsupport ⇑(f i) ⊆ U) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) ∧
      (∫ ω, F ω * ∏ i, ω (f i) ∂μ.toMeasure) ≠ 0 := by
  obtain ⟨g, n, hg, hgU, hne⟩ := Detect.exists_power hμ hF hn
  obtain ⟨b, hb⟩ := (hg.isCompact.image (continuous_apply (0 : Fin 3))).bddBelow
  let r : Rigid := ⟨1, by simp, Pi.single 0 (1-b)⟩
  let V := {x : Point 2 | 0 < x 0} ∩ r.motion.symm ⁻¹' U
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter (hU.preimage r.motion.symm.continuous)
  have hpush : tsupport ⇑(r.push g) ⊆ V := by
    rw [show ⇑(r.push g) = ⇑g ∘ r.motion.symm from funext (r.push_apply g),
      tsupport_comp_eq_preimage]
    intro x hx
    refine ⟨?_, hgU hx⟩
    have hl : b ≤ r.motion.symm x 0 := hb ⟨_, hx, rfl⟩
    have ht (w : Point 2) : r.motion w 0 = w 0 + (1-b) := by simp [Rigid.motion_apply, r]
    have he := ht (r.motion.symm x)
    rw [r.motion.apply_symm_apply] at he
    change 0 < x 0
    linarith
  obtain ⟨f, ⟨e, he⟩, hw, hf⟩ :=
    Detect.exists_sortable_pull hμ r hg hpush hV (fun _ h => h.1) hne
  have hp (i) (x : Point 2) (hx : x ∈ tsupport ⇑(r.pull (f i))) :
      r.motion x ∈ tsupport ⇑(f i) := by
    rwa [show ⇑(r.pull (f i)) = ⇑(f i) ∘ r.motion from funext (r.pull_apply (f i)),
      tsupport_comp_eq_preimage, Set.mem_preimage] at hx
  refine ⟨n, fun i => r.pull (f i), fun i => r.pull_compact (hw i).compact, ?_, ?_, hf⟩
  · intro i x hx
    obtain ⟨_, _, _, hs, ht⟩ := (hw i).ball
    have hm : r.motion.symm (r.motion x) ∈ U := (ht (hs (hp i x hx))).2
    rwa [r.motion.symm_apply_apply] at hm
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => hij (congrArg e h)) with h|h
    · exact (lt_irrefl _) (he i j h _ (hp _ x hx) _ (hp _ x hy))
    · exact (lt_irrefl _) (he j i h _ (hp _ x hy) _ (hp _ x hx))

/-- To test orthogonality on an open set it suffices to use finite products
with mutually disjoint compact supports in that set, including the empty product. -/
theorem of_tests (hU : IsOpen U)
    (hz : ∀ (n : ℕ) (f : Fin n → RealTest), (∀ i, HasCompactSupport ⇑(f i)) →
      (∀ i, tsupport ⇑(f i) ⊆ U) →
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
      (∫ ω, F ω * ∏ i, ω (f i) ∂μ.toMeasure) = 0) :
    ∀ G ∈ localSpace μ U, ⟪F, G⟫ = 0 := by
  let P := KernelScale.space μ U
  have he (G : Ambient μ) (hG : G ∈ P) : ⟪P.starProjection F, G⟫ = ⟪F, G⟫ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hG]
  have hp : P.starProjection F = 0 := by
    by_contra hn
    obtain ⟨n, f, hc, hf, hd, hne⟩ := detect_tests hμ hU (P.starProjection_apply_mem F) hn
    have hm := UniqueCFT.field_product_memLp hμ f
    have hu : hm.toLp _ ∈ P := by
      have hm' : Measurable[localField U] (fun ω : TemperedField => ∏ i, ω (f i)) :=
        Finset.measurable_fun_prod _ fun i _ => measurable_eval (hc i) (hf i)
      exact mem_lpMeas_iff_aestronglyMeasurable.mpr
        (hm'.aestronglyMeasurable.congr hm.coeFn_toLp.symm)
    have hpair (X : Ambient μ) : ⟪X, hm.toLp _⟫ = ∫ ω, X ω * ∏ i, ω (f i) ∂μ.toMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with ω hω
      rw [Real.inner_apply, hω]
    exact hne ((hpair _).symm.trans ((he _ hu).trans ((hpair F).trans (hz n f hc hf hd))))
  intro G hG
  rw [← he G hG, hp, inner_zero_left]

end StressTensor.IsingIII.RadialSpin.Odd.Density
