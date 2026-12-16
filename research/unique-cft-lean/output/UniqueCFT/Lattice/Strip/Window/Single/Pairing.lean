module

public import UniqueCFT.Lattice.Strip.Window.Single.Insertion
public import UniqueCFT.Entropy.Kosaki.GermRecord

/-! Bounded observations on both sides of a recovered local operator.
The matrix element is evaluated in the original critical spin law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open Coupling (law limit_law)
open Likelihood (sample sample_law)
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S V : ℕ → Finset PlaneSite} (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)

include hV in
theorem exists_bounded_observation (f : Plane μ) (hf : ∀ᵐ z ∂μ.toMeasure, |f.val z| ≤ 1) :
    ∃ F : ∀ n, Pattern (V n) → ℝ, (∀ n z, |F n z| ≤ 1) ∧
      Tendsto (fun n => observe r n (V n) (F n)) atTop (𝓝 (embed μ f)) := by
  have hb : ∀ᵐ ω ∂law μ, |embed μ f ω| ≤ 1 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving f.val (limit_law μ),
      (limit_law μ).quasiMeasurePreserving.ae hf] with ω h h'
    exact (congrArg abs h).trans_le h'
  choose F hF he using fun n => record_projection_bounded
    (Germ.measurable_read r.measure V n) (embed μ f) zero_le_one hb
  have ht := GermLimit.recovery (hV.limit r) f.val f.property
  exact ⟨F, hF, ht.congr fun n => Lp.ext ((he n).trans (observe_ae r n _ (F n)).symm)⟩

variable {X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}
    {x : Plane μ →L[ℝ] Plane μ} {F G : ∀ n, Pattern (V n) → ℝ} {f g : Plane μ}

theorem act_limit (hX : Approximates r hs hV X x)
    (hg : Tendsto (fun n => observe r n (V n) (G n)) atTop (𝓝 (embed μ g))) :
    Tendsto (fun n => observe r n (V n) (act ν (hs n) (X n) (G n))) atTop
      (𝓝 (embed μ (x g))) := by
  let u n := Update.encode (chart ν (hs n)) (fun z _ => G n z)
  have hu : StrongApproximation (coupling r hs hV).compare u g := by
    apply (coupling r hs hV).strong_of_tendsto
    refine hg.congr fun n => ?_
    change _ = (draw ν (sample_law r n) (V n)).lift ((chart ν (hs n)).read (u n))
    rw [show (chart ν (hs n)).read (u n) = (fun z _ => G n z) from Update.read_encode _ _]
    rfl
  have ht := (coupling r hs hV).strong_iff.mp (hX.strong.act _ _ hu)
  refine ht.congr fun n => ?_
  change (draw ν (sample_law r n) (V n)).lift ((chart ν (hs n)).read
    (Fiber.actExterior _ (X n) (u n))) = _
  rw [read_action, show (chart ν (hs n)).read (u n) = (fun z _ => G n z) from
    Update.read_encode _ _]
  rfl

theorem pairing_limit (hX : Approximates r hs hV X x)
    (hf : Tendsto (fun n => observe r n (V n) (F n)) atTop (𝓝 (embed μ f)))
    (hg : Tendsto (fun n => observe r n (V n) (G n)) atTop (𝓝 (embed μ g))) :
    Tendsto (fun n => ∫ σ, F n (readPattern (V n) (planeRead σ)) *
      act ν (hs n) (X n) (G n) (readPattern (V n) (planeRead σ)) ∂ν.val.toMeasure)
      atTop (𝓝 ⟪f, x g⟫) := by
  have ht := hf.inner (𝕜 := ℝ) (act_limit r hs hV hX hg)
  rw [(embed μ).inner_map_map] at ht
  refine ht.congr fun n => ?_
  let H := act ν (hs n) (X n) (G n)
  let w (σ : SpinConfiguration) := F n (readPattern (V n) (planeRead σ)) *
    H (readPattern (V n) (planeRead σ))
  have hm : Measurable w :=
    (measurable_of_finite (fun z => F n z * H z)).comp
      ((show Measurable (readPattern (V n)) from
        Measurable.of_eval fun i => measurable_pi_apply i.val).comp measurable_planeRead)
  change _ = ∫ σ, w σ ∂ν.val.toMeasure
  rw [L2.inner_def, ← (r.measure n).map_eq, integral_map (r.measure n).measurable.aemeasurable
    hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [observe_ae r n _ (F n), observe_ae r n _ H] with ω h₁ h₂
  rw [h₁, h₂, Real.inner_apply]
  rfl


end Single

end UniqueCFT.StripWindow
end
