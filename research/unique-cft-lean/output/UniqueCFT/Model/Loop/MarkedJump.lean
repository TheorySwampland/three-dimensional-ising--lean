module

public import UniqueCFT.Model.Loop.ChannelScale
public import UniqueCFT.Model.Loop.MixedJump
public import UniqueCFT.Model.Loop.MixedMotion
public import UniqueCFT.Conformal.Planar.Mixed.Inset
public import UniqueCFT.Lattice.Planar.Mixed.Clip
public import UniqueCFT.Entropy.Curve.MixedExact
import Mathlib.Analysis.Normed.MulAction

/-! A classical marking may grow together with a quantum window.
Only the quantum window needs strict growth after scaling. Monotone
growth of the marking suffices to shrink the opposite quantum side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Pulse Entropy.Sweep Entropy.Planar Geometry.Wedge Spectrum
open Set Metric Narrow Bornology

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {ξ : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p ξ μ)
    (hR : IsWightmanReconstruction μ R) {A K : ℝ → Set ℂ} {f : ℝ → ℝ} {l r Δ k : ℝ}

private theorem marked_closure (U T : Set ℂ) :
    closure (U ∪ T \ closure U) = closure (U ∪ T) := by
  apply Subset.antisymm (closure_mono (union_subset_union Subset.rfl sdiff_subset))
  apply closure_minimal _ isClosed_closure
  rintro z (hz|hz)
  · exact subset_closure (.inl hz)
  by_cases he : z ∈ closure U
  · exact closure_mono subset_union_left he
  exact subset_closure (.inr ⟨hz,he⟩)

theorem mixed_from_scaled (hs : IsScaleCovariant μ Δ) (hk : 0 < k) {U W V : Set ℂ}
    (hp : PlanePartition U W V)
    (he : (mixed hμ hR ((fun z => k⁻¹ • z) ⁻¹' V) ((fun z => k⁻¹ • z) ⁻¹' W)).commutant =
      mixed hμ hR ((fun z => k⁻¹ • z) ⁻¹' U) ((fun z => k⁻¹ • z) ⁻¹' W)) :
    (mixed hμ hR V W).commutant = mixed hμ hR U W := by
  obtain ⟨u,_,hm⟩ := mixed_similarity hμ hR hs 1 0 (inv_pos.mpr hk)
  simp only [rotation_apply,Circle.coe_one,one_mul,sub_zero] at hm
  have hu (B : Set ℂ) (ho : IsOpen B) :
      mixed hμ hR ((fun z => k⁻¹ • z) ⁻¹' B) ((fun z => k⁻¹ • z) ⁻¹' W) =
        conjugate u (mixed hμ hR B W) := by
    rw [mixed,mixed,(hm B).1 ho,(hm W).2,PulseWord.Algebra.conjugate_join]
  rw [hu _ hp.right,hu _ hp.left,conjugate_commutant] at he
  simpa only [conjugate_inv] using congrArg (conjugate u⁻¹) he

theorem countable_marked (hs : IsScaleCovariant μ Δ) (hlr : l < r)
    (hf : ∀ t ∈ Icc l r, 0 < f t)
    (ho : ∀ t ∈ Icc l r, IsOpen (A t))
    (hb : ∀ t ∈ Icc l r, IsBounded (A t))
    (hc : ∀ t ∈ Icc l r, CurveCover (frontier (A t)))
    (hm : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      ∀ z ∈ closure (A s), (f s / f t) • z ∈ A t)
    (hk : ∀ t ∈ Icc l r, IsOpen (K t))
    (hk' : ∀ t ∈ Icc l r, CurveCover (frontier (K t)))
    (hk'' : ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, s < t →
      ∀ z ∈ K s, (f s / f t) • z ∈ K t) :
    {s ∈ Ioo l r | ¬ Curve.MixedExact (planeNet (completedGround hμ hR).net)
      (diagonal hμ hR) (A s) (K s \ closure (A s))}.Countable := by
  let P := fun t => K t \ closure (A t)
  let D := fun t => (closure (A t ∪ K t))ᶜ
  let g := fun t (z : ℂ) => (f t)⁻¹ • z
  let U := fun t => g t ⁻¹' A t
  let V := fun t => g t ⁻¹' D t
  let W := fun t => g t ⁻¹' P t
  have hp (t : ℝ) (ht : t ∈ Icc l r) : PlanePartition (A t) (P t) (D t) := by
    have hi : Disjoint (A t) (P t) := disjoint_left.mpr fun _ hz h => h.2 (subset_closure hz)
    have hh := PlanePartition.standard (ho t ht) ((hk t ht).sdiff isClosed_closure)
      (hc t ht) ((hk' t ht).frontier_diff ((hc t ht).mono frontier_closure_subset)) hi
    rw [marked_closure] at hh
    exact hh
  have hu (t : ℝ) (ht : t ∈ Icc l r) : PlanePartition (U t) (W t) (V t) := by
    have he : MixedInset.shrink 0 (f t)⁻¹ = g t := by
      funext z
      simp only [MixedInset.shrink,smul_zero,sub_zero,g]
    have hh := (hp t ht).shrink 0 (inv_pos.mpr (hf t ht))
    rw [he] at hh
    exact hh
  have ht (s : ℝ) (hs' : s ∈ Icc l r) (t : ℝ) (ht' : t ∈ Icc l r) (hst : s < t) :
      closure (U s) ⊆ U t := by
    intro z hz
    have hi : (f s)⁻¹ • z ∈ closure (A s) :=
      (show Continuous (g s) by unfold g; fun_prop).closure_preimage_subset _ hz
    have hh := hm s hs' t ht' hst _ hi
    rwa [div_eq_inv_mul,mul_smul,smul_inv_smul₀ (hf _ hs').ne'] at hh
  have hv (s : ℝ) (hs' : s ∈ Icc l r) (t : ℝ) (ht' : t ∈ Icc l r) (hst : s < t) :
      V t ⊆ V s := by
    have hi : A s ∪ K s ⊆ (fun z => (f s / f t) • z) ⁻¹' (A t ∪ K t) := by
      rintro z (hz|hz)
      · exact .inl (hm s hs' t ht' hst z (subset_closure hz))
      exact .inr (hk'' s hs' t ht' hst z hz)
    have hh : closure (A s ∪ K s) ⊆ (fun z => (f s / f t) • z) ⁻¹' closure (A t ∪ K t) :=
      (closure_mono hi).trans ((show Continuous (fun z : ℂ => (f s / f t) • z) by
        fun_prop).closure_preimage_subset _)
    intro z hz hs''
    have hx : (f s / f t) • ((f s)⁻¹ • z) ∈ closure (A t ∪ K t) := hh hs''
    rw [div_eq_inv_mul,mul_smul,smul_inv_smul₀ (hf _ hs').ne'] at hx
    exact hz hx
  have hh := countable_mixed_exception hμ hR hlr hu (by
    intro s hs' t ht' hst
    have hi := ht s hs' t ht' hst
    exact ⟨.inl (Curve.bounded_scale (inv_pos.mpr (hf _ hs')) (hb _ hs')),
      subset_closure.trans hi,hv s hs' t ht' hst,
      (PlanePartition.away_closure (hu t ht').left (hu t ht').left_right).mono_left hi⟩)
  apply hh.mono
  rintro t ⟨ht',hn⟩
  refine ⟨ht',fun he => hn ?_⟩
  unfold Curve.MixedExact
  rw [marked_closure]
  exact (mixed_from_scaled hμ hR hs (hf t (Ioo_subset_Icc_self ht'))
    (hp t (Ioo_subset_Icc_self ht')) he).le

end UniqueCFT.GNS
end
