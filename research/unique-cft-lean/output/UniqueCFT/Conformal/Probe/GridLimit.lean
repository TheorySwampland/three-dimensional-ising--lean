module

public import UniqueCFT.Conformal.Probe.LocalReports
public import UniqueCFT.Conformal.Probe.GridFamily
public import UniqueCFT.Conformal.Probe.Interpolation.Assembly
import Mathlib.Tactic.Positivity

/-! Microscopic limits for a single supported deformation. The constants
are fixed independently of the mesh, the report space and the number
of labels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory QFTInfra.Foundation Filter Set Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision Overlap Lattice.Collision

universe u
variable {ι : Type*} {l : Filter ι} {D I : ι → Finset Site}
  {B : ι → Type u} [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℝ (B i)]
  {R T : ι → ℝ} {a : ∀ i, ↥(D i) → B i} {b : ∀ i, ↥(I i) → B i}
  {C P L w : ℝ} {ν : CriticalState} {V : Set (Point 2)}

/-- The two grids both refine. They need not be commensurate. On
every compact subset of the target patch the exterior model array
eventually vanishes. -/
structure GridLimit (l : Filter ι) (ν : CriticalState) (C L w : ℝ) (V : Set (Point 2))
    (R T : ι → ℝ) (a : ∀ i, ↥(D i) → B i) (b : ∀ i, ↥(I i) → B i) : Prop where
  model : Tendsto R l atTop
  input : Tendsto T l atTop
  reports : ∀ᶠ i in l, LocalReports ν C L w V (R i) (T i) (a i) (b i)
  quiet : ∀ τ : ℝ, 0 < τ → ∀ᶠ i in l, Quiet V τ (R i) (a i)

namespace GridLimit

variable [∀ i, MeasurableSpace (B i)] [∀ i, BorelSpace (B i)] [∀ i, FiniteDimensional ℝ (B i)]
    (p : Parameter.{u} ν P C L)
    (hloc : LocalWindows.{u} ν p.γ C p.W p.c p.K p.δ)
    (hw : 0 < w) (hδ : w ≤ p.δ)

include hloc

theorem subwindow [IsFiniteMeasure (volume.restrict V)]
    (h : GridLimit l ν C L w V R T a b) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ i in l, Subwindow (inputLaw (b i)) (exteriorPrior (a i)) (field ν (D i) (R i))
      (volume.restrict V) (p.geometry hw hδ).s p.c p.K p.W r := by
  filter_upwards [h.reports, atTop_mesh h.model hr 1, atTop_mesh h.input hr 1]
    with i hi hR hT
  exact hi.subwindow p hloc hw hδ hr hR hT

variable {W U : Set (Point 2)} {f g : Point 2 → Point 2}
    {A G : Point 2 → Point 2 →L[ℝ] Point 2} {H : ℝ}
    [IsFiniteMeasure (volume.restrict (f '' U))]
    (h : GridLimit l ν C L w (f '' U) R T a b)
    (F : Patch W U f g A G H)
    (hs : ∀ x ∈ U, g x ≠ f x → closedBall x w ⊆ U)

include h F hs

theorem budget (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, Budget (inputLaw (b i))
      ((locations volume n).restrict (region (f '' U) n ε))
      (2 / R i) (axes axis) (rates (velocity U f g))
      (kernel (exteriorPrior (a i)) (field ν (D i) (R i)) n)
      (derivativeCost (p.geometry hw hδ).s 3 (2 * H) p.derivativeConstant n) := by
  obtain ⟨N, hN⟩ := (p.geometry hw hδ).s.covers_exists hε
  have hr := (p.geometry hw hδ).s.width_pos N
  filter_upwards [h.reports, h.subwindow p hloc hw hδ _ hr, atTop_mesh h.model hr p.J,
    atTop_mesh h.model hw 8, h.quiet (w / 4) (by positivity)]
    with i hi hwin hR hR' hq
  exact p.budget hw hδ hN hR (hwin.dyadic (g := p.geometry hw hδ) p.diameter) hi.diameter
    (fun _ ht => F.spatial_buffer hw p.ratios.padding hR' hq hs ht)
    (fun _ ht => F.inner.speed F.edge ht) n

/-- The uniform kernel conclusion, for all finite orders. The last
argument isolates the only non-derivative cutoff needed at the edge. -/
theorem estimates_of_tails
    (htails : ∀ n, SmallTails l (fun i => inputLaw (b i)) (volume.restrict (f '' U)) (f '' U)
      (fun i => kernel (exteriorPrior (a i)) (field ν (D i) (R i)) n)) :
    KernelEstimates l (fun i => inputLaw (b i)) (fun i => exteriorPrior (a i))
      (fun i => field ν (D i) (R i)) volume (volume.restrict (f '' U)) U
      (fun i => 2 / R i) axis (line f g) (velocity U f g)
      (p.geometry hw hδ).s (2 * H) 8 p.derivativeConstant p.c p.K := by
  have hj : (2 : ℝ) ^ Module.finrank ℝ (Fin 3 → ℝ) = 8 := by norm_num
  rw [← hj]
  refine F.estimates volume ?_ ?_ (fun i => measurable_exteriorPrior (a i))
    (fun i => exteriorPrior_nonneg (a i)) (fun i => exteriorPrior_sum (a i))
    (Eventually.of_forall fun i => measurable_field ν (D i) (R i))
    p.dose_pos p.moment p.label_le_derivative ?_ htails
    (fun n => Eventually.of_forall fun i => kernel_local ν (a i) (R i) n)
    (eventual_modulus ν h.model h.quiet) (h.budget p hloc hw hδ F hs)
  · exact (h.model.eventually (eventually_gt_atTop 0)).mono fun _ hi => div_pos two_pos hi
  · exact tendsto_const_nhds.div_atTop h.model
  · exact (h.subwindow p hloc hw hδ w hw).mono fun _ hi => hi.full le_rfl

end GridLimit
end UniqueCFT.Probe
end
