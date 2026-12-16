module

public import UniqueCFT.Entropy.Repair.LoopTest
public import UniqueCFT.Entropy.Loop.Control
public import UniqueCFT.Geometry.LoopColumn

/-! The fixed-cutoff observables and unweighted shells of the sampled
lattice loop are integrable on every compact test law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Sweep ArcLoop MeasureTheory Real Set Filter

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : Finset Site → ℝ}
    {M a b : ℝ} {N R r : Ω → ℝ}

private theorem observed_interval {H : Ω → ℝ → ℝ} (hab : a ≤ b)
    (hf : Observed (μ.prod (volume.restrict (Ioc a b))) (Function.uncurry H)) :
    Observed μ (fun x => ∫ t in a..b, H x t) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine ⟨hf.measurable.stronglyMeasurable.integral_prod_right.measurable, ?_⟩
  obtain ⟨C,hc⟩ := hf.bounded
  refine ⟨∫ _ in Ioc a b, C, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hc] with x hx
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (integrable_const C)
    (hx.mono fun _ h => by rw [Real.norm_eq_abs]; exact h)

theorem observed_deficit (h : StripEntropy S M) (hN : Observed μ N) (hR : Measurable R)
    (hr : Observed μ r) {ψ φ : Ω → ℝ} (hψ : Measurable ψ) (hφ : Measurable φ) :
    Observed μ (fun x => N x ^ 2 * r x * (rootMean S (N x*r x) -
      angular S (N x * R x + N x * r x) (N x * r x) (ψ x) (φ x))) := by
  have hx := hN.measurable.mul hR
  have hy := (hN.mul hr).measurable
  have ha : Observed μ (fun x =>
      angular S (N x * R x + N x * r x) (N x * r x) (ψ x) (φ x)) :=
    ⟨angular_family S (hx.add hy) hy hψ hφ, M,
      Eventually.of_forall fun _ => angular_bound h.site _ _ _ _⟩
  simpa only [sq] using ((hN.mul hN).mul hr).mul ((h.observed_root hy).sub ha)

theorem shell_observed (h : StripEntropy S M) (hN : Observed μ N) (hR : Observed μ R)
    (hr : Observed μ r) (hn : ∀ x, 0 < N x) (hp : ∀ x, 0 < r x)
    (hg : ∀ x, r x ≤ 2 * R x) (hb : b ∈ Ioc 0 π) :
    Observed μ (fun x => (measureLoop h (Gap.scaled (hn x) (hp x) (hg x))).shell b) := by
  have hd := (hR.add hr).left sectorLaw
  have he : b / 4 ≤ b / 2 := by linarith [hb.1]
  have ht : 3*angleWidth ≤ 4*angleWidth := by linarith [angleWidth_pos]
  let ν := (volume : Measure ℝ).restrict (Ioc (b/4) (b/2))
  have hu := (hN.left sectorLaw).left ν
  have hv := (hr.left sectorLaw).left ν
  have hw := ((hR.left sectorLaw).left ν).measurable
  apply (Observed.const μ 8).mul
  apply observed_interval ht
  apply hd.mul
  apply Observed.add
  · apply observed_interval he
    exact observed_deficit h hu hw hv measurable_fst.snd measurable_snd
  apply observed_interval he
  exact observed_deficit h hu hw hv measurable_fst.snd (measurable_const.sub measurable_snd)

private theorem zero_control : ForceControl (fun _ _ _ => 0) π 0 := by
  refine ⟨pi_pos, le_rfl, measurable_const, fun _ _ _ _ => monotoneOn_const, ?_, ?_⟩
  · exact fun _ _ _ _ _ _ => le_rfl
  exact fun _ _ _ _ _ _ => by simp

def column [IsFiniteMeasure μ] (h : StripEntropy S M) (hN : Observed μ N)
    (hR : Observed μ R) (hr : Observed μ r) (hn : ∀ x, 0 < N x) (hp : ∀ x, 0 < r x)
    (hg : ∀ x, r x ≤ 2 * R x) : LoopColumn Ω ℂ where
  μ := μ
  s x := measureLoop h (Gap.scaled (hn x) (hp x) (hg x))
  good := Eventually.of_forall fun x => measureLoop_controlled h _ (by linarith [hg x,hp x]) (hp x)
  integrable := by
    intro b hb
    obtain ⟨_,hh⟩ := loop_test h zero_control hN hR hr (Observed.const μ b) (Observed.const μ 0)
      hn hp hg (fun _ => hb.1.le) (fun _ => hb.2) (Eventually.of_forall fun _ => hb)
    exact hh.transfer.integrable
  finite := fun _ hb => (shell_observed h hN hR hr hn hp hg hb).integrable

end UniqueCFT.Entropy.Repair
end
