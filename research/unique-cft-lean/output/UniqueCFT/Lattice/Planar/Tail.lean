module

public import UniqueCFT.Lattice.Planar.TailLimit
public import UniqueCFT.Lattice.Planar.SeamLimit
public import UniqueCFT.Lattice.Planar.Cover

/-! A planar observable unaffected by every bounded update away from a
fixed window is read on the window itself. First add an escaping remote
part to a regular neighborhood. Remove the remote part by the lattice
localization theorem, then shrink the neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Set Filter Metric MeasureTheory Coupling
open Narrow (CurveCover)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

namespace Coupling

open StripWindow.Germ UniqueCFT.Transfer

/-- The tail at spatial infinity adds no planar readings even
conditionally on keeping a fixed region with rectifiable boundary. -/
theorem localGerm_away (hμ : IsSubsequentialScalingLimit ν p a μ)
    {U : Set ℂ} (hU : CurveCover (frontier U))
    {f : TemperedField → ℝ} (hf : MemLp f 2 μ.toMeasure)
    (ht : ∀ k : ℕ, AEStronglyMeasurable[localGerm (U ∪ (ball 0 (k : ℝ))ᶜ)] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm U] f μ.toMeasure := by
  let W (k : ℕ) := U ∪ (ball (0 : ℂ) (k : ℝ))ᶜ
  have hw (k : ℕ) : CurveCover (frontier (W k)) := by
    have he : CurveCover (frontier (ball (0 : ℂ) (k : ℝ))ᶜ) := by
      rw [frontier_compl]
      exact (CurveCover.sphere 0 _).mono frontier_ball_subset_sphere
    exact (hU.union he).mono ((frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
  have he (m : ℕ) : ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) (m : ℝ), z ∈ W k ↔ z ∈ U := by
    filter_upwards [eventually_gt_atTop m] with k hk
    intro z hz
    have hb : z ∈ ball (0 : ℂ) (k : ℝ) :=
      mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (Nat.cast_lt.mpr hk))
    exact ⟨fun h => h.resolve_right (fun hh => hh hb), Or.inl⟩
  have hm (k : ℕ) : hf.toLp f ∈ germSpace μ (W k) :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ((ht k).congr hf.coeFn_toLp.symm)
  obtain ⟨_, _, ⟨r⟩⟩ := Transfer.exists_realization (ν := ν) hμ
  have hx := (disks_exhaust r.limit.1).localize r hU hw he hm
  exact (mem_lpMeas_iff_aestronglyMeasurable.mp hx).congr hf.coeFn_toLp

end Coupling

namespace Entropy.Planar.Patch

variable (u : Patch)

theorem exterior_nonempty : (closure u.window)ᶜ.Nonempty :=
  Filter.nonempty_of_mem u.compact_window.compl_mem_cocompact

/-- Every bounded part of the exterior separated from the window can
be removed in a single local update. -/
theorem cover_exterior {V : Set ℂ} (ho : IsOpen V) (hv : closure u.window ⊆ V) (k : ℕ) :
    ∃ j : Patch, closure j.window ⊆ (closure u.window)ᶜ ∧
      j.coreᶜ ⊆ V ∪ (ball 0 (k : ℝ))ᶜ := by
  have hs : closedBall (0 : ℂ) (k : ℝ) \ V ⊆ (closure u.window)ᶜ :=
    fun _ h h' => h.2 (hv h')
  obtain ⟨j,hj,hc⟩ := covers_compact isClosed_closure.isOpen_compl u.exterior_nonempty hs
    ((isCompact_closedBall _ _).diff ho)
  refine ⟨j, hj, ?_⟩
  intro z hz
  by_cases h : z ∈ V
  · exact Or.inl h
  exact Or.inr fun hb => hz (hc ⟨ball_subset_closedBall hb, h⟩)

theorem tail_memLp (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : TemperedField → ℝ} (hf : MemLp f 2 μ.toMeasure)
    (hloc : ∀ j : Patch, closure j.window ⊆ (closure u.window)ᶜ →
      AEStronglyMeasurable[localGerm j.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm u.window] f μ.toMeasure := by
  rw [← localGerm_closure]
  apply germ_of_thickening u.compact_window.isBounded
  intro δ hδ
  have hsub : closure u.window ⊆ thickening δ (closure u.window) := self_subset_thickening hδ _
  obtain ⟨i, hi, hc⟩ := covers_compact isOpen_thickening
    (u.window_nonempty.mono (subset_closure.trans hsub)) hsub u.compact_window
  refine AEStronglyMeasurable.mono (localGerm_mono (i.inside.trans (subset_closure.trans hi))) ?_
  apply localGerm_away (ν := ν) hμ i.core_cover hf
  intro k
  obtain ⟨j,hj,hv⟩ := u.cover_exterior i.open_core hc k
  exact (hloc j hj).mono (localGerm_mono hv)

theorem tail (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : TemperedField → ℝ} (hf : ∃ K, ∀ᵐ x ∂μ.toMeasure, |f x| ≤ K)
    (hloc : ∀ j : Patch, closure j.window ⊆ (closure u.window)ᶜ →
      AEStronglyMeasurable[localGerm j.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm u.window] f μ.toMeasure := by
  obtain ⟨j, hj, _⟩ := u.cover_exterior isOpen_univ (subset_univ _) 0
  obtain ⟨K,hK⟩ := hf
  exact u.tail_memLp (ν := ν) hμ (MemLp.of_bound ((hloc j hj).mono (localGerm_le _)) K
    (by simpa only [Real.norm_eq_abs] using hK)) hloc

theorem tail_complex (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : TemperedField → ℂ} (hf : ∃ K, ∀ᵐ x ∂μ.toMeasure, ‖f x‖ ≤ K)
    (hloc : ∀ j : Patch, closure j.window ⊆ (closure u.window)ᶜ →
      AEStronglyMeasurable[localGerm j.coreᶜ] f μ.toMeasure) :
    AEStronglyMeasurable[localGerm u.window] f μ.toMeasure := by
  obtain ⟨K,hK⟩ := hf
  have hr := u.tail (ν := ν) hμ (f := fun x => (f x).re)
    ⟨K, hK.mono fun _ h => (Complex.abs_re_le_norm _).trans h⟩ (fun j h => (hloc j h).re)
  have hi := u.tail (ν := ν) hμ (f := fun x => (f x).im)
    ⟨K, hK.mono fun _ h => (Complex.abs_im_le_norm _).trans h⟩ (fun j h => (hloc j h).im)
  apply ((Complex.continuous_ofReal.comp_aestronglyMeasurable hr).add
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hi).mul_const Complex.I)).congr
  exact Eventually.of_forall fun ω => Complex.re_add_im (f ω)

end Entropy.Planar.Patch
end UniqueCFT
end
