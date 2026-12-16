module

public import UniqueCFT.Entropy.Contact.Path
public import UniqueCFT.Entropy.WordArm

/-! A planar net with the three seam identities of a straight tube.
The two-cut equation is derived before any finiteness assumption is
made on contact information. No absolute entropy is assigned to a disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open PulseWord.Algebra TopologicalSpace Set
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {r u v w : ℝ}

/-- Contact at a cut of the real axis, with its disk centered at x. -/
def cutContact (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r x u v : ℝ) : ℝ≥0∞ :=
  chargeAt Ω (M (diskAt r x)) (join (M (diskAt r x)) (M (leftAt r x u))) (M (rightAt r x v))

/-- Net properties needed for the chain. The last three gluing assertions
specify exactly where a codimension-one seam must be removable. -/
structure StraightNet (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (r : ℝ) : Prop where
  isotone : Monotone M
  locality : ∀ {A B}, Disjoint A B → Apart (M A) (M B)
  disk : ∀ x, Approximable (M (diskAt r x))
  left : ∀ x u, 0 < u → Approximable (M (leftAt r x u))
  right : ∀ x v, 0 < v → Approximable (M (rightAt r x v))
  translate : ∀ x u v, 0 < u → 0 < v →
    cutContact Ω M r x u v = cutContact Ω M r 0 u v
  right_seam : ∀ v w, 0 < v → 0 < w →
    M (rightAt r 0 (v+w)) = join (M (rightAt r 0 v)) (M (rightAt r v w))
  left_seam : ∀ u v, 0 < u → 0 < v →
    M (leftAt r v (u+v)) = join (M (leftAt r v v)) (M (leftAt r 0 u))
  tube_seam : ∀ v, 0 < v →
    join (M (diskAt r 0)) (M (rightAt r 0 v)) =
      join (M (diskAt r v)) (M (leftAt r v v))

namespace StraightNet

theorem monotone_right (hn : StraightNet Ω M r) (u : ℝ) (hvw : v ≤ w) :
    cutContact Ω M r 0 u v ≤ cutContact Ω M r 0 u w := by
  apply chargeAt_mono
  apply hn.isotone
  rw [rightAt_zero,rightAt_zero]
  exact rightArm_mono r hvw

theorem swap (hn : StraightNet Ω M r) (hΩ : ‖Ω‖ = 1)
    (x : ℝ) (hu : 0 < u) (hv : 0 < v) :
    cutContact Ω M r x u v =
      chargeAt Ω (M (diskAt r x)) (join (M (diskAt r x)) (M (rightAt r x v))) (M (leftAt r x u)) :=
  (hn.disk x).symmetry hΩ (hn.left x u hu) (hn.right x v hv)
    (hn.locality (disjoint_left_disk _ _ _)).symm (hn.locality (disjoint_disk_right _ _ _))
    (hn.locality (disjoint_left_right r x hu.le hv.le))

/-- Cut the same finite tube at 0 and at v. The common outer increment
is identified by the full middle tube and conditional symmetry. -/
theorem chain [SeparableSpace H] (hn : StraightNet Ω M r)
    (hΩ : ‖Ω‖ = 1) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    cutContact Ω M r 0 u (v+w) + cutContact Ω M r 0 v w =
      cutContact Ω M r 0 u v + cutContact Ω M r 0 (u+v) w := by
  have h₁ := hn.locality (disjoint_left_disk r 0 u)
  have h₂ := hn.locality (disjoint_disk_right r 0 v)
  have h₃ := hn.locality (disjoint_left_right r 0 hu.le hv.le)
  have h₄ : Apart (M (rightAt r 0 v)) (M (rightAt r v w)) := by
    simpa only [zero_add] using hn.locality (disjoint_right_pair r 0 hv.le hw.le)
  have h₅ : Apart (M (diskAt r 0)) (M (rightAt r v w)) := by
    have hs := rightAt_shift_subset r 0 w hv.le
    rw [zero_add] at hs
    exact hn.locality ((disjoint_disk_right _ _ _).mono_right hs)
  have h₆ : Apart (M (leftAt r 0 u)) (M (rightAt r v w)) := by
    have hs := rightAt_shift_subset r 0 w hv.le
    rw [zero_add] at hs
    exact hn.locality ((disjoint_left_right _ _ hu.le (add_pos hv hw).le).mono_right hs)
  have h₇ := hn.locality (disjoint_left_disk r v v)
  have h₈ := hn.locality (disjoint_disk_right r v w)
  have h₉ := hn.locality (disjoint_left_right r v hv.le hw.le)
  have h₁₀ : Apart (M (leftAt r v v)) (M (leftAt r 0 u)) := by
    simpa only [zero_add] using hn.locality (disjoint_left_pair r 0 hu.le hv.le)
  have h₁₁ : Apart (M (leftAt r 0 u)) (M (diskAt r v)) := by
    apply hn.locality
    have ht := disjoint_left_tube r 0 hu.le hv.le
    rw [zero_add] at ht
    apply ht.mono_right
    rw [diskAt,← tube_singleton]
    exact tube_mono hv.le le_rfl _
  have hL := hn.left 0 u hu
  have hR := hn.right v w hw
  have hfirst := (hn.disk 0).arm_split hΩ hL (hn.right 0 v hv) hR h₁.symm h₂ h₅ h₃ h₆ h₄
  have hsecond := (hn.disk v).arm_split hΩ hR (hn.left v v hv) hL h₈ h₇.symm h₁₁.symm
    h₉.symm h₆.symm h₁₀
  have : Nontrivial H := ⟨Ω,0,by intro h; simp [h] at hΩ⟩
  have hmid := ((hn.disk 0).join_of_apart (hn.right 0 v hv) h₂).symmetry hΩ hR hL
    (h₅.join_left h₄) (h₁.symm.join_left h₃.symm) h₆.symm
  change chargeAt _ _ _ _ = chargeAt _ _ _ _ at hmid
  rw [← hn.translate v v w hv hw,← hn.translate v (u+v) w (add_pos hu hv) hw,
    hn.swap hΩ v hv hw, hn.swap hΩ v (add_pos hu hv) hw]
  unfold cutContact
  rw [hn.right_seam v w hv hw,hfirst,← hmid,hn.tube_seam v hv,hn.left_seam u v hu hv,hsecond]
  ac_rfl

end StraightNet
end UniqueCFT.Entropy.Sweep
end
