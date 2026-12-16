module

public import UniqueCFT.Model.Loop.MarkedJump
public import UniqueCFT.Model.Loop.StateRegion
public import UniqueCFT.Model.Loop.Fill

/-! The quantum window may have omitted rectifiable seams. Fill those
seams for the buffered comparison, then put the original window back.
The auxiliary marking is chosen once in the scaled coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Sweep.Curve Spectrum
open Set Metric Narrow Bornology
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {A : ℝ → Set ℂ} {f : ℝ → ℝ} {l r Δ k : ℝ}
    {Y K : Set ℂ}

theorem mark_filled (hy : Region Y)
    (he : MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR)
      (interior (closure Y)) (K \ closure (interior (closure Y)))) :
    MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR)
      Y (K \ closure Y) := by
  have hi : Y ⊆ interior (closure Y) := interior_maximal subset_closure hy.isOpen
  have hh : closure (interior (closure Y)) = closure Y :=
    Subset.antisymm (closure_minimal interior_subset isClosed_closure) (closure_mono hi)
  have hf := curve_fill hμ hR hy.isOpen isOpen_interior hi
    (hy.curve.mono (show interior (closure Y) \ Y ⊆ frontier Y from
      fun _ hz => ⟨interior_subset hz.1,fun h => hz.2 (interior_subset h)⟩))
  unfold MixedExact at he ⊢
  rw [hh,closure_union,hh,hf] at he
  rwa [closure_union]

theorem countable_surface (hs : IsScaleCovariant μ Δ) (hlr : l < r)
    (hf : ∀ t ∈ Icc l r, 0 < f t)
    (ha : ∀ t ∈ Icc l r, Region (A t))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      ∀ z ∈ closure (A s), (f s / f t) • z ∈ interior (closure (A t)))
    (hk : Region K) :
    {s ∈ Ioo l r | ¬ MixedExact (planeNet (completedGround hμ hR).net)
      (diagonal hμ hR) (A s) ((fun z => f s • z) ⁻¹' K \ closure (A s))}.Countable := by
  let F (t : ℝ) := interior (closure (A t))
  let W (t : ℝ) := (fun z => f t • z) ⁻¹' K
  have hi (x) (hx : x ∈ Icc l r) (y) (hy : y ∈ Icc l r) (hxy : x < y) :
      ∀ z ∈ closure (F x), (f x / f y) • z ∈ F y :=
    fun _ hz => hm x hx y hy hxy _ (closure_minimal interior_subset isClosed_closure hz)
  have ht (x) (_ : x ∈ Icc l r) (y) (hy : y ∈ Icc l r) (_ : x < y) :
      ∀ z ∈ W x, (f x / f y) • z ∈ W y := by
    intro z hz
    change f y • ((f x / f y) • z) ∈ K
    rw [smul_smul,mul_div_cancel₀ _ (hf y hy).ne']
    exact hz
  have hc (x) (hx : x ∈ Icc l r) : CurveCover (frontier (W x)) := by
    simpa only [inv_inv] using scale_curve (inv_pos.mpr (hf x hx)) hk.curve
  have hj := countable_marked hμ hR hs hlr hf (fun _ _ => isOpen_interior)
    (fun _ h => (ha _ h).bounded.closure.subset interior_subset)
    (fun _ h => (ha _ h).curve.mono (frontier_interior_subset.trans frontier_closure_subset))
    hi (fun _ _ => hk.isOpen.preimage (by fun_prop)) hc ht
  apply hj.mono
  rintro x ⟨hx,hn⟩
  exact ⟨hx,fun he => hn (mark_filled hμ hR (ha x (Ioo_subset_Icc_self hx)) he)⟩

end UniqueCFT.GNS
end
