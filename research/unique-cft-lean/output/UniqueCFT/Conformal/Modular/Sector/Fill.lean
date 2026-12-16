module

public import UniqueCFT.Geometry.Sector.Fill
public import UniqueCFT.Conformal.Modular.Inclusion.Cut
public import UniqueCFT.Conformal.Modular.Table.Spike.Result
public import UniqueCFT.Conformal.Modular.Table.Translation
public import UniqueCFT.Entropy.Pulse.FrameMotion

/-!
# Recovery of a finite family of null tips

Transport the positive side of a puncture to a flat cut, fill its
missing point by the bounded-spike theorem, then use local generation
to reassemble the exterior. The reflection may be taken at any height.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector Geometry.Pulse UniqueCFT.Modular.Inclusion Entropy.Pulse Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (K : Kinematics G) (D : CutData K.system)
    {R : ℝ} (V : RailMotion G.net G.vacuum R)

def flattenAction (z : ℝ) : Motion H :=
  Table.translation D.translation (-R,0,-R) * (V.op * K.weyl.op 0 (-z))

theorem flatten_image (z : ℝ) {S : Set Point} (hs : IsOpen S) :
    conjugate (flattenAction K D V z) (G.net.alg S) = G.net.alg (flatten z '' S) := by
  rw [flattenAction, conjugate_mul, conjugate_mul, K.weyl_image _ _ _ hs,
    V.image _ (open_weylMove _ _ hs), Table.translate_eq (N := G.net) D.covariant,
    image_image, image_image]
  congr 2
  funext p
  change (R - _ + -R, _ + 0, R - _ + -R) = (0 - _, _, 0 - _)
  simp only [add_zero,Prod.mk.injEq]
  refine ⟨?_,rfl,?_⟩ <;> ring

variable [TopologicalSpace.SeparableSpace H] {A B z : ℝ} {Z : Finset ℝ}

include D V in
theorem side_le (ha : 0 < A) (hab : A ≤ B) (hz : z ∉ Z) :
    G.net.alg (side A B Z z) ≤ G.net.alg (punctured A B (insert z Z)) := by
  have ht := isOpen_punctured ha B (insert z Z)
  rw [← conjugate_inv (flattenAction K D V z) (G.net.alg (punctured A B (insert z Z))),
      ← conjugate_le, flatten_image _ _ _ _ (isOpen_side ha _ _ _), flatten_image _ _ _ _ ht]
  obtain ⟨h,hc,hb,he,hs⟩ := exists_flat_cut ha hab hz
  rw [he]
  exact Table.Spike.cut_le_of_spike K D h hc hb
    (fun g _ hg _ h0 => G.net.mono (hs g hg h0))

include D V in
theorem fill_tip (ha : 0 < A) (hab : A ≤ B) (hz : z ∉ Z) :
    G.net.alg (punctured A B Z) ≤ G.net.alg (punctured A B (insert z Z)) := by
  refine G.net.generate _ _ (isOpen_punctured ha _ _) ?_
  intro p hp
  rcases punctured_cover ha (ha.trans_le hab) Z z hp with h | h
  · exact ⟨_,isOpen_punctured ha _ _,h,le_rfl⟩
  · exact ⟨_,isOpen_side ha _ _ _,h,side_le K D V ha hab hz⟩

include D V in
theorem punctured_eq (ha : 0 < A) (hab : A ≤ B) (Z : Finset ℝ) :
    G.net.alg (punctured A B Z) = G.net.alg (exterior A) := by
  classical
  refine le_antisymm (G.net.mono fun _ hp => hp.1) ?_
  induction Z using Finset.induction_on with
  | empty => rw [punctured_empty]
  | @insert z Z hz ih => exact ih.trans (fill_tip K D V ha hab hz)

end UniqueCFT.Modular.Sector
end
