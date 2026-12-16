module

public import UniqueCFT.Entropy.Pulse.SeamLocal
public import UniqueCFT.Entropy.TypeI.Transport

/-! Transport of the horizontal annular estimate to a boosted plane.
Only a longitudinal boost and a null translation are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

variable {r : ℝ}

theorem tilt_unitary (S : System H) (hr : 0 < r) (c : ℝ) :
    ∃ u : Motion H, ∀ U, IsOpen U → conjugate u (S.net.alg U) = S.net.alg (tilt hr c '' U) := by
  refine ⟨S.weyl.vertical c * S.modular.boost (S.net.cut 0) r⁻¹, fun U ho => ?_⟩
  have he : boost r⁻¹ = tilt hr 0 := by
    funext p
    simp [boost, tilt_apply, div_eq_mul_inv, mul_comm]
  have hg : IsOpen (boost r⁻¹ '' U) := by
    rw [he]
    exact (tilt hr 0).isOpenMap _ ho
  have ht : (fun x => nullMove 0 0 c (boost r⁻¹ x)) = tilt hr c := by
    funext p
    simp [boost, nullMove, tilt_apply, div_eq_mul_inv, mul_comm]
  rw [conjugate_mul, S.boost_image _ (inv_pos.mpr hr) _ ho, S.vertical_image _ _ hg,
    image_image, ht]

theorem tilt_pushes (S : System H) (hr : 0 < r) (d : ℝ) :
    Pushes S.net (tilt hr d) := by
  obtain ⟨u,hu⟩ := tilt_unitary S hr d
  intro U V hU hV h
  rw [← hu U hU, ← hu V hV]
  exact conjugate_mono u h

theorem tilt_annular (h : TypeI.AnnularSplit (planeNet S.net)) (hr : 0 < r) (d : ℝ) :
    TypeI.AnnularSplit (chartNet S.net (tilt hr d)) := by
  obtain ⟨u,hu⟩ := tilt_unitary S hr d
  refine TypeI.AnnularSplit.congr (h.move u) ?_
  intro U ho
  rw [Function.comp_apply,planeNet_open _ ho]
  exact hu _ (isOpen_develop ho)

end UniqueCFT.Entropy.Pulse
end
