module

public import UniqueCFT.Lattice.Curve.GuardCover
public import UniqueCFT.Lattice.Curve.Window
public import UniqueCFT.Lattice.Planar.Transform
public import UniqueCFT.Lattice.Planar.Mixed.Contract
import Mathlib.Tactic.Linarith

/-! A single countable family of pairs of guards works after arbitrary
choices of frame and scale. Compactness is needed only for the particular
cut being covered. No continuity of the choice of guards is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.LineCut

open Set Metric Narrow Bornology TopologicalSpace
open scoped NNReal

private def disk (i : ℕ × ℚ) : Set ℂ := ball (denseSeq ℂ i.1) (i.2 : ℝ)

private def patch (s : Finset (ℕ × ℚ)) : Set ℂ := ⋃ i ∈ s, disk i

private theorem patch_region (s : Finset (ℕ × ℚ)) : Region (patch s) := by
  induction s using Finset.induction_on with
  | empty => simpa [patch] using Region.empty
  | @insert i s _ ih =>
    rw [patch,Finset.set_biUnion_insert]
    have hd : Region (disk i) :=
      ⟨isOpen_ball,isBounded_ball,(CurveCover.sphere _ _).mono frontier_ball_subset_sphere⟩
    exact hd.union ih

private theorem disk_inside {A : Set ℂ} (ho : IsOpen A) {x : ℂ} (hx : x ∈ A) :
    ∃ i, x ∈ disk i ∧ disk i ⊆ A := by
  obtain ⟨δ,hδ,hi⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (half_pos hδ)
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℂ).exists_dist_lt x hq
  refine ⟨(n,q),mem_ball.mpr hn,?_⟩
  intro y hy
  apply hi
  rw [mem_ball]
  have he : dist y (denseSeq ℂ n) < q := mem_ball.mp hy
  exact (dist_triangle_right y x (denseSeq ℂ n)).trans_lt (by linarith only [hn,he,hq'])

private theorem compact_patch {K A : Set ℂ} (hk : IsCompact K) (ho : IsOpen A) (hi : K ⊆ A) :
    ∃ s, K ⊆ patch s ∧ patch s ⊆ A := by
  let I := {i : ℕ × ℚ // disk i ⊆ A}
  have he : K ⊆ ⋃ i : I, disk i.val := by
    intro x hx
    obtain ⟨i,hx',hi'⟩ := disk_inside ho (hi hx)
    exact mem_iUnion.mpr ⟨⟨i,hi'⟩,hx'⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun i : I => disk i.val)
    (fun _ => isOpen_ball) he
  refine ⟨s.image Subtype.val,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hi,hx'⟩
  intro y hy
  obtain ⟨i,hi,hy'⟩ := mem_iUnion₂.mp hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact j.property hy'

private theorem side_patch {p : LineCut} (h : p.Valid) (f : ℂ ≃ₜ ℂ) (i : Bool) :
    ∃ s, thickening p.δ (p.cut i) ⊆ f ⁻¹' patch s ∧
      f ⁻¹' patch s ⊆ thickening (2*p.δ) (p.cut i) := by
  have hb : IsBounded (p.cut i) :=
    isBounded_iff_forall_norm_le.mpr ⟨p.R,fun _ hz => h.support_le hz.1.1.1⟩
  let K := closure (thickening p.δ (p.cut i))
  let A := thickening (2*p.δ) (p.cut i)
  have hk : IsCompact K := hb.thickening.isCompact_closure
  have hi : K ⊆ A := (closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' (mul_pos two_pos p.positive)
      (show p.δ < 2*p.δ by linarith only [p.positive]) _)
  obtain ⟨s,hs,ht⟩ := compact_patch (hk.image f.continuous)
    ((show IsOpen A from isOpen_thickening).preimage f.symm.continuous)
    (by
      rintro _ ⟨z,hz,rfl⟩
      rw [mem_preimage,f.symm_apply_apply]
      exact hi hz)
  refine ⟨s,fun z hz => hs (mem_image_of_mem _ (subset_closure hz)),fun z hz => ?_⟩
  have hz' : f.symm (f z) ∈ A := ht hz
  rwa [f.symm_apply_apply] at hz'

/-- Uniformly countable list, also valid for a shifted scaling center. -/
theorem exists_protection_frame :
    ∃ M : Set (Bool → Set ℂ), M.Countable ∧ (∀ C ∈ M, ∀ i, Region (C i)) ∧
      ∀ p : LineCut, p.Valid → ∀ f : ℂ ≃ₜ ℂ, ∀ K : ℝ≥0, LipschitzWith K f.symm →
        ∃ C ∈ M, p.Protect (fun i => f ⁻¹' C i) := by
  let choose (s : Finset (ℕ × ℚ) × Finset (ℕ × ℚ)) (i : Bool) :=
    patch (if i then s.1 else s.2)
  refine ⟨range choose,countable_range _,?_,?_⟩
  · rintro _ ⟨s,rfl⟩ i
    exact patch_region _
  intro p hp f K hf
  choose s hs ht using side_patch hp f
  have hm : (fun i => patch (s i)) ∈ range choose :=
    ⟨(s true,s false),funext fun i => by cases i <;> rfl⟩
  refine ⟨_,hm,hs,ht,fun i => Planar.Patch.cover_preimage hf (patch_region (s i)).curve,?_⟩
  intro i
  rw [← f.image_symm]
  exact hf.isBounded_image (patch_region (s i)).bounded

theorem exists_protection :
    ∃ M : Set (Bool → Set ℂ), M.Countable ∧ (∀ C ∈ M, ∀ i, Region (C i)) ∧
      ∀ p : LineCut, p.Valid → ∀ f : ℝ, 0 < f →
        ∃ C ∈ M, p.Protect (fun i => (fun z => f • z) ⁻¹' C i) := by
  obtain ⟨M,hM,hR,h⟩ := exists_protection_frame
  refine ⟨M,hM,hR,fun p hp f hf => ?_⟩
  exact h p hp (Coupling.ScaleSample.plane hf).toHomeomorph _
    (Coupling.ScaleSample.plane hf).symm.lipschitzWith

theorem exists_protection_center :
    ∃ M : Set (Bool → Set ℂ), M.Countable ∧ (∀ C ∈ M, ∀ i, Region (C i)) ∧
      ∀ p : LineCut, p.Valid → ∀ c : ℂ, ∀ f : ℝ, 0 < f →
        ∃ C ∈ M, p.Protect (fun i => (fun z => f • (z-c) + c) ⁻¹' C i) := by
  obtain ⟨M,hM,hR,h⟩ := exists_protection_frame
  refine ⟨M,hM,hR,fun p hp c f hf => ?_⟩
  obtain ⟨K,hK⟩ := Planar.MixedInset.lipschitz c hf
  have he : (fun z => f • (z-c) + c) = ⇑(Planar.MixedInset.homeo c hf) := by
    funext z
    change f • (z-c) + c = f • z - (f-1) • c
    rw [smul_sub,sub_smul,one_smul,sub_sub_eq_add_sub,sub_add_eq_add_sub]
  rw [he]
  exact h p hp _ K hK

end UniqueCFT.Entropy.Sweep.Curve.LineCut
end
