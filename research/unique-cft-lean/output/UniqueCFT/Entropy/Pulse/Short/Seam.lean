module

public import UniqueCFT.Geometry.Pulse.Short.Rest
public import UniqueCFT.Entropy.Pulse.NotchSeam
import Mathlib.Tactic.Linarith

/-! A fixed opening in the horizontal plane. The algebra of the mobile
piece is defined by a relative commutant. No exact duality theorem
for the particular rectangle is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Aperture

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge PulseWord.Algebra Set Sweep Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {w : ℝ} {f g : Profile} {z : ℂ}

def piece (N : Net H) (w : ℝ) (f : Profile) :=
  cap (N.alg (opposite f)) (N.alg (leftover w 0))

theorem exterior (hh : HorizontalRemoval N) (k : Small w f) :
    N.alg (Geometry.Pulse.Short.outside w) ≤
      join (N.alg (opposite f)) (N.alg (leftover w 0)) := by
  refine hh 0 _ _ isClosed_closure.isOpen_compl ?_
  intro z hz hn
  have he : plane z ∈ Geometry.Pulse.Short.outside w := by
    change z ∈ plane ⁻¹' develop (closure (Geometry.Pulse.Short.box w))ᶜ
    rwa [plane_develop]
  rcases lt_or_gt_of_ne hn with hu|hu
  · have h : plane z ∈ opposite 0 := by
      change reflect (plane z) ∈ region (-(0 : Profile))
      rw [neg_zero]
      change reflect (plane z) ∈ region (Geometry.Wedge.const 0)
      rw [region_const]
      exact ⟨neg_pos.mpr hu,neg_pos.mpr hu⟩
    exact ⟨_,isOpen_opposite f,region_anti (neg_le_neg k.nonneg) h,le_join_left _ _⟩
  · have h : plane z ∈ region (Geometry.Wedge.const 0) := by
      rw [region_const]
      exact ⟨hu,hu⟩
    exact ⟨_,leftover_open w 0,⟨h,he⟩,le_join_right _ _⟩

theorem inner (hl : Local N.alg) (w : ℝ) (f : Profile) :
    N.alg (region f ∩ develop (Geometry.Pulse.Short.box w)) ≤ piece N w f := by
  have h₁ : Apart (N.alg (region f ∩ develop (Geometry.Pulse.Short.box w))) (N.alg (opposite f)) :=
    Apart.symm ((hl.opposite_le f).trans (anti (N.mono inter_subset_left)))
  have h₂ : Apart (N.alg (region f ∩ develop (Geometry.Pulse.Short.box w))) (N.alg (leftover w 0)) := by
    refine hl _ _ (leftover_open w 0) ((isOpen_region _).inter
      (isOpen_develop (open_rectangle _ _ _))) (fun _ hp _ hq => ?_)
    exact spacelike_develop (disjoint_compl_left.mono_right subset_closure) hp.2 hq.2
  exact h₁.join_right h₂

theorem disjoint (hh : HorizontalRemoval N) (k : Small w f) (g : Profile) :
    Apart (piece N w f) (N.alg (leftover w g)) :=
  anti ((N.mono (show leftover w g ⊆ Geometry.Pulse.Short.outside w from inter_subset_right)).trans
    (exterior hh k))

private theorem classification (hw : 0 < w) (h₀ : 0 < z.im)
    (h₁ : z.re ≠ -w) (h₂ : z.re ≠ w) (h₃ : z.im ≠ w) :
    z ∈ Geometry.Pulse.Short.box w ∨ z ∉ closure (Geometry.Pulse.Short.box w) := by
  apply or_iff_not_imp_right.mpr
  rw [not_not,box_closed hw]
  intro hz
  exact ⟨⟨lt_of_le_of_ne (abs_le.mp hz.1).1 h₁.symm,
    lt_of_le_of_ne (abs_le.mp hz.1).2 h₂⟩,h₀,lt_of_le_of_ne hz.2.2 h₃⟩

theorem rim (hh : HorizontalRemoval N) (hr : PlanarRigid Ω (planeNet N))
    (hl : Local N.alg) (h : Remote w g) (k : Small w f)
    (hz : z ∈ Geometry.Pulse.Short.annulus w) (hu : 0 < z.im) :
    plane z ∈ N.localRegion (join (piece N w f) (N.alg (leftover w g))) := by
  let A := ball z 1 ∩ (above 0 ∩ plane ⁻¹' (region g ∩ region f))
  let B := A ∩ {y : ℂ | y.re ≠ -w}
  let C := B ∩ {y : ℂ | y.re ≠ w}
  have hA : IsOpen A := isOpen_ball.inter ((open_above _).inter
    (((isOpen_region _).inter (isOpen_region _)).preimage continuous_plane))
  have hb : Bornology.IsBounded A := isBounded_ball.subset inter_subset_left
  have hB : IsOpen B := hA.inter (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hC : IsOpen C := hB.inter (isOpen_ne_fun Complex.continuous_re continuous_const)
  have hv : z ∈ A :=
    ⟨mem_ball_self one_pos,hu,h.annulus hz hu,k.annulus hz hu⟩
  refine ⟨_,isOpen_develop hA,
    (show z ∈ plane ⁻¹' develop A by rwa [plane_develop]),?_⟩
  rw [← planeNet_open _ hA]
  refine (hh.vertical hr hA hb (-w)).trans
    ((hh.vertical hr hB (hb.subset inter_subset_left) w).trans ?_)
  change planeNet N C ≤ _
  rw [planeNet_open _ hC]
  apply hh w _ _ hC
  intro y hy h₃
  have hy' : y ∈ A := hy.1.1
  rcases classification h.pos hy'.2.1 hy.1.2 hy.2 h₃ with ht|ht
  · have ha : plane y ∈ develop (Geometry.Pulse.Short.box w) := by
      change y ∈ plane ⁻¹' develop (Geometry.Pulse.Short.box w)
      rwa [plane_develop]
    exact ⟨_,(isOpen_region f).inter (isOpen_develop (open_rectangle (-w) w w)),
      ⟨hy'.2.2.2,ha⟩,(inner hl w f).trans (le_join_left _ _)⟩
  have he : plane y ∈ Geometry.Pulse.Short.outside w := by
    change y ∈ plane ⁻¹' develop (closure (Geometry.Pulse.Short.box w))ᶜ
    rwa [plane_develop]
  exact ⟨_,leftover_open w g,⟨hy'.2.2.1,he⟩,le_join_right _ _⟩

end UniqueCFT.Entropy.Pulse.Aperture
end
