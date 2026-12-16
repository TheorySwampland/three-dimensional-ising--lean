module

public import UniqueCFT.Entropy.Collar.Room
public import UniqueCFT.Lattice.Narrow.Separator
import UniqueCFT.Lattice.Planar.SeamLimit
import Mathlib.Tactic.Linarith

/-! Finite unions of round windows with a common interval of admissible
radii. The interval leaves room to choose a continuity point of the
field algebra without altering the two physical supports. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Probe

open Set Metric Bornology UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Narrow

def mesh (P : Set ℂ) (a : ℝ) := ⋃ p ∈ P, ball p a

def patch (R : ℝ) (P : Set ℂ) (a : ℝ) := mesh P a \ closedBall 0 R

structure Fits (K W P : Set ℂ) (a : ℝ) : Prop where
  finite : P.Finite
  covers : K ⊆ mesh P a
  inside : closure (mesh P a) ⊆ W

variable {P Q K W : Set ℂ} {a c R b δ h : ℝ}

theorem open_mesh (P : Set ℂ) (a : ℝ) : IsOpen (mesh P a) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem open_patch (R : ℝ) (P : Set ℂ) (a : ℝ) : IsOpen (patch R P a) :=
  (open_mesh P a).sdiff isClosed_closedBall

theorem bounded_mesh (hp : P.Finite) (a : ℝ) : IsBounded (mesh P a) :=
  (isBounded_biUnion hp).mpr fun _ _ => isBounded_ball

theorem mesh_mono (P : Set ℂ) : Monotone (mesh P) := by
  intro a c hac z hz
  obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨p,hp,ball_subset_ball hac hz⟩

theorem mesh_strict (hp : P.Finite) (hac : a < c) : closure (mesh P a) ⊆ mesh P c := by
  rw [mesh,hp.closure_biUnion]
  intro z hz
  obtain ⟨p,hp',hz⟩ := mem_iUnion₂.mp hz
  exact mem_iUnion₂.mpr ⟨p,hp',closedBall_subset_ball hac (closure_ball_subset_closedBall hz)⟩

theorem patch_cover (hp : P.Finite) (R a : ℝ) : CurveCover (frontier (patch R P a)) := by
  have hs : frontier (mesh P a) ⊆ ⋃ p ∈ P, sphere p a := by
    intro z hz
    obtain ⟨x,hx,hx'⟩ := mem_iUnion₂.mp
      (hp.frontier_biUnion_subset (fun x => ball x a) hz)
    exact mem_iUnion₂.mpr ⟨x,hx,frontier_ball_subset_sphere hx'⟩
  have hc : CurveCover (frontier (mesh P a)) := by
    apply CurveCover.mono _ hs
    simpa only [hp.mem_toFinset] using CurveCover.biUnion hp.toFinset
      (f := fun x => sphere x a) (fun x _ => CurveCover.sphere x a)
  exact hc.frontier_diff ((CurveCover.sphere _ _).mono frontier_closedBall_subset_sphere)

theorem patch_union (R : ℝ) (P Q : Set ℂ) (a : ℝ) :
    patch R (P ∪ Q) a = patch R P a ∪ patch R Q a := by
  have he : mesh (P ∪ Q) a = mesh P a ∪ mesh Q a := by
    ext z
    simp only [mesh,mem_iUnion,mem_union]
    aesop
  rw [patch,he,union_sdiff_distrib]
  rfl

theorem rotate_patch (R : ℝ) (P : Set ℂ) (a : ℝ) (θ : Circle) :
    rotation θ '' patch R P a = patch R (rotation θ '' P) a := by
  ext z
  obtain ⟨w,rfl⟩ := (rotation θ).surjective z
  simp only [mem_image,(rotation θ).injective.eq_iff,exists_eq_right,patch,mem_sdiff,
    mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
  have he : rotation θ w ∈ mesh (rotation θ '' P) a ↔ w ∈ mesh P a := by
    constructor
    · intro hw
      obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := mem_iUnion₂.mp hw
      exact mem_iUnion₂.mpr ⟨x,hx,by rwa [mem_ball,LinearIsometryEquiv.dist_map] at h⟩
    intro hw
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨rotation θ x,mem_image_of_mem _ hx,
      by rwa [mem_ball,LinearIsometryEquiv.dist_map]⟩
  rw [he]

private theorem fit (hk : IsCompact K) (ha : 0 < a) (hi : thickening (2*a) K ⊆ W) :
    ∃ P, ∀ c ∈ Ioo a (2*a), Fits K W P c := by
  obtain ⟨P,hP,hf,hc⟩ := Metric.finite_approx_of_totallyBounded hk.totallyBounded a ha
  refine ⟨P,fun c hu => ⟨hf,hc.trans (mesh_mono P hu.1.le),?_⟩⟩
  intro z hz
  obtain ⟨p,hp,hz⟩ := mem_iUnion₂.mp (mesh_strict hf hu.2 hz)
  exact hi (mem_thickening_iff.mpr ⟨p,hP hp,hz⟩)

theorem Short.meshes (g : Short R b δ h) (hh : 0 < h) :
    ∃ a > 0, ∃ P Q, ∀ c ∈ Ioo a (2*a),
      Fits (reserve R b δ) (rearRoom R b) P c ∧
      Fits (closure (crown R b δ h)) (frontRoom R b h) Q c := by
  obtain ⟨x,hx,hX⟩ := (reserve_compact R b δ).exists_thickening_subset_open
    (open_rearRoom _ _) g.rear_room
  obtain ⟨y,hy,hY⟩ := g.crown_compact.exists_thickening_subset_open
    (open_frontRoom _ _ _) (g.front_room hh)
  let a := min x y / 2
  have ha : 0 < a := half_pos (lt_min hx hy)
  have h₁ : 2*a ≤ x := by unfold a; linarith only [min_le_left x y]
  have h₂ : 2*a ≤ y := by unfold a; linarith only [min_le_right x y]
  obtain ⟨P,hP⟩ := fit (reserve_compact R b δ) ha ((thickening_mono h₁ _).trans hX)
  obtain ⟨Q,hQ⟩ := fit g.crown_compact ha ((thickening_mono h₂ _).trans hY)
  exact ⟨a,ha,P,Q,fun c hc => ⟨hP c hc,hQ c hc⟩⟩

end UniqueCFT.Geometry.Collar.Probe
end
