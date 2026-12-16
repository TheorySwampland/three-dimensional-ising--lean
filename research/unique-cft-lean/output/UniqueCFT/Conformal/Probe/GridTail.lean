module

public import UniqueCFT.Conformal.Probe.GridLimit
public import UniqueCFT.Lattice.Overlap.Localized.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! All kernel estimates on the actual spatial field. In particular,
the boundary layer is estimated before the position profiles are
pulled back along the patch motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe.GridLimit

open MeasureTheory QFTInfra.Foundation Filter Set Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision Overlap Lattice.Collision

universe u
variable {ι : Type*} {l : Filter ι} [l.NeBot] {D I : ι → Finset Site}
  {B : ι → Type u} [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
  {R T : ι → ℝ} {a : ∀ i, ↥(D i) → B i} {b : ∀ i, ↥(I i) → B i}
  {C P L w M : ℝ} {ν : CriticalState} {V : Set (Point 2)}
  (p : Parameter.{u} ν P C L) (hloc : LocalWindows.{u} ν p.γ C p.W p.c p.K p.δ)
  (hw : 0 < w) (hδ : w ≤ p.δ) (hC : 0 < C) (hM : 0 ≤ M)

include hloc hw hδ hC hM

theorem tails [IsFiniteMeasure (volume.restrict V)]
    (h : GridLimit l ν C L w V R T a b) (hm : volume.restrict V ≤ Sampling.localVolume M)
    (hV : IsOpen V) (n : ℕ) :
    SmallTails l (fun i => inputLaw (b i)) (volume.restrict V) V
      (fun i => kernel (exteriorPrior (a i)) (field ν (D i) (R i)) n) := by
  have hW : 4 ≤ p.W := by nlinarith [p.ratios.sep_large, p.diameter]
  have hdim : Module.finrank ℝ (Point 2) = 3 := by
    change Module.finrank ℝ (Fin 3 → ℝ) = 3
    simp
  have hsp : ∀ᵐ x ∂volume.restrict V, ‖x‖ ≤ M := by
    filter_upwards [ae_mono hm (ae_restrict_mem measurableSet_closedBall)] with x hx
    simpa only [mem_closedBall, dist_zero_right] using hx
  refine tails_of_subwindow volume hdim hV (ae_restrict_mem hV.measurableSet) hM hsp
    (fun i => measurable_exteriorPrior (a i)) (fun i => exteriorPrior_nonneg (a i))
    (fun i => exteriorPrior_sum (a i)) (fun i => measurable_field ν (D i) (R i))
    p.dose_pos p.moment hW (s := (p.geometry hw hδ).s)
    (fun r hr _ => h.subwindow p hloc hw hδ r hr) n ?_
  intro ε hε
  obtain ⟨i, hi⟩ := h.reports.exists
  obtain ⟨τ, d, hτ, _, hd, ht⟩ :=
    hloc.boundary_cutoff hC (by linarith) p.dose_pos p.moment hw (hδ.trans p.small_le)
      hδ hm (hi.wide_diameter p hw) n hε
  refine ⟨d, hd, ?_⟩
  intro S hS hs
  filter_upwards [h.reports, atTop_mesh h.model hτ 1, atTop_mesh h.input hτ 1]
    with j hj hR hT
  obtain ⟨s, ms, hclose, hdose, he⟩ :=
    hj.finite_sampler (pos_of_mul_pos_right (zero_lt_one.trans_le hR) hτ.le)
  rw [← setIntegral_kernel_sq_congr he]
  exact ht hR hT hj.model hj.input hdose (fun u hu _ => hj.range p hτ hR hT u hu)
    ms hclose S hS hs

theorem estimates {W U : Set (Point 2)} {f g : Point 2 → Point 2}
    {A G : Point 2 → Point 2 →L[ℝ] Point 2} {H : ℝ}
    [IsFiniteMeasure (volume.restrict (f '' U))]
    (h : GridLimit l ν C L w (f '' U) R T a b)
    (hm : volume.restrict (f '' U) ≤ Sampling.localVolume M)
    (F : Patch W U f g A G H)
    (hs : ∀ x ∈ U, g x ≠ f x → closedBall x w ⊆ U) :
    KernelEstimates l (fun i => inputLaw (b i)) (fun i => exteriorPrior (a i))
      (fun i => field ν (D i) (R i)) volume (volume.restrict (f '' U)) U
      (fun i => 2 / R i) axis (line f g) (velocity U f g)
      (p.geometry hw hδ).s (2 * H) 8 p.derivativeConstant p.c p.K :=
  h.estimates_of_tails p hloc hw hδ F hs
    (h.tails p hloc hw hδ hC hM hm F.open_image)

end UniqueCFT.Probe.GridLimit
end
