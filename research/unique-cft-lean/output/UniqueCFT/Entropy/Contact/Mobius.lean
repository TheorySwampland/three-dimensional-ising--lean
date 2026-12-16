module

public import UniqueCFT.Entropy.Contact.Fractional
public import UniqueCFT.Geometry.Kelvin
import UniqueCFT.Entropy.SweepRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Every planar fractional transformation with a finite pole is a
composition of an affine map, spherical inversion, reflection and
another affine map. One motion implements this decomposition for all
windows whose closures miss the pole.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open UniqueCFT.Geometry Wedge Set Bornology
open scoped ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {a : ℂ}

private theorem bounded_image {f : ℂ → ℂ} (hf : Continuous f) {E : Set ℂ} (he : IsBounded E) :
    IsBounded (f '' E) :=
  (he.isCompact_closure.image hf).isBounded.subset (image_mono subset_closure)

/-- The image convention for complex affine maps. -/
theorem PlanarRigid.affine_image (hr : PlanarRigid Ω M)
    (hs : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z))
    (ha : a ≠ 0) (b : ℂ) :
    ∃ u : Motion H, u Ω = Ω ∧ ∀ E : Set ℂ, IsOpen E → IsBounded E →
      M ((fun z => a*z+b) '' E) = conjugate u (M E) := by
  let c := direction a
  let r := ‖a‖
  have hp : 0 < r := norm_pos_iff.mpr ha
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have he : (r : ℂ) * (c : ℂ) = a := norm_mul_direction a
  obtain ⟨u,hu,hU⟩ := hs r⁻¹ (inv_pos.mpr hp)
  obtain ⟨v,hv,hV⟩ := hr c⁻¹ (rotation c⁻¹ b)
  refine ⟨v*u,show v (u Ω) = Ω by rw [hu,hv],fun E ho hb => ?_⟩
  have hφ : (fun z : ℂ => r⁻¹ • z) ⁻¹' E = (fun z : ℂ => (r:ℂ)*z) '' E := by
    ext z
    rw [mem_preimage,Complex.real_smul,Complex.ofReal_inv,mem_image]
    exact ⟨fun h => ⟨_,h,mul_inv_cancel_left₀ hn z⟩,fun ⟨x,hx,h⟩ => by
      rw [← h,inv_mul_cancel_left₀ hn]; exact hx⟩
  have hA : IsOpen ((fun z : ℂ => r⁻¹ • z) ⁻¹' E) :=
    ho.preimage (continuous_id'.const_smul r⁻¹)
  have hB : IsBounded ((fun z : ℂ => r⁻¹ • z) ⁻¹' E) := by
    rw [hφ]
    exact bounded_image (continuous_const.mul continuous_id) hb
  rw [conjugate_mul,← hU E ho hb,← hV _ hA hB,hφ]
  apply congrArg M
  ext z
  simp only [mem_image,mem_preimage,rotation_apply,← mul_sub]
  have h₁ : (↑(c⁻¹) : ℂ) * ↑c = 1 := by
    rw [← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  have h₂ : (↑c : ℂ) * ↑(c⁻¹) = 1 := (mul_comm _ _).trans h₁
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [← he]
  constructor
  · intro h
    rw [← h,add_sub_cancel_right,mul_assoc,mul_left_comm,← mul_assoc (↑(c⁻¹) : ℂ),h₁,one_mul]
  intro h
  have hx := congrArg ((c : ℂ) * ·) h
  rw [← mul_assoc (↑c : ℂ) (↑(c⁻¹) : ℂ),h₂,one_mul,mul_left_comm] at hx
  rw [mul_assoc,hx,sub_add_cancel]

/-- Covariance under similarities, reflection and one unit inversion
suffices for all complex fractional maps away from their poles. -/
theorem PlanarFractional.of_kelvin (hr : PlanarRigid Ω M)
    (hs : ∀ r : ℝ, 0 < r → PlanarMap Ω M M (fun z => r • z))
    (hc : PlanarMap Ω M M (fun z => conj z))
    (hk : ∃ u : Motion H, u Ω = Ω ∧ ∀ E : Set ℂ, IsOpen E → IsBounded E →
      0 ∉ closure E → M (Kelvin.inv ⁻¹' E) = conjugate u (M E)) : PlanarFractional Ω M := by
  intro A B C D h
  by_cases hz : C = 0
  · subst C
    simp only [mul_zero,sub_zero] at h
    have ha := left_ne_zero_of_mul h
    have hd := right_ne_zero_of_mul h
    obtain ⟨u,hu,he⟩ := hr.affine_image hs (div_ne_zero ha hd) (B/D)
    refine ⟨u,hu,fun E ho hb _ => ?_⟩
    simpa only [zero_mul,zero_add,add_div,div_mul_eq_mul_div] using he E ho hb
  let f : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ C hz).trans (Homeomorph.addRight D)
  let a := (B*C-A*D)/C
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp h).symm) hz
  obtain ⟨u,hu,hU⟩ := hr.affine_image hs hz D
  obtain ⟨v,hv,hV⟩ := hk
  obtain ⟨w,hw,hW⟩ := hc
  obtain ⟨q,hq,hQ⟩ := hr.affine_image hs ha (A/C)
  refine ⟨q*(w*(v*u)),show q (w (v (u Ω))) = Ω by rw [hu,hv,hw,hq],fun E ho hb hp => ?_⟩
  have hf : IsOpen (f '' E) := f.isOpenMap _ ho
  have hF := bounded_image f.continuous hb
  have h₀ : 0 ∉ closure (f '' E) := by
    have he := closure_minimal (image_mono (f := ⇑f) (subset_closure (s := E)))
      (hb.isCompact_closure.image f.continuous).isClosed
    intro h₀
    obtain ⟨z,hz',h₁⟩ := he h₀
    exact hp z hz' h₁
  have hm := Kelvin.open_preimage hf h₀
  have hn := Kelvin.bounded_preimage h₀
  have hW' := hW _ hm hn
  have hconj : Function.Involutive (conj : ℂ → ℂ) := starRingEnd_self_apply
  rw [← hconj.image_eq_preimage_symm] at hW'
  have hw' : IsOpen (conj '' (Kelvin.inv ⁻¹' (f '' E))) := Complex.conjCLE.isOpenMap _ hm
  have hq' := hQ _ hw' (bounded_image Complex.continuous_conj hn)
  have hh : M (f '' E) = conjugate u (M E) := hU _ ho hb
  rw [conjugate_mul,conjugate_mul,conjugate_mul,← hh,← hV _ hf hF h₀,← hW',← hq',
    ← Kelvin.image_eq,image_image,image_image,image_image]
  apply congrArg M
  apply Set.image_congr
  intro z hz'
  have hne := hp z (subset_closure hz')
  change (A*z+B)/(C*z+D) = a * conj (Kelvin.inv (C*z+D)) + A/C
  rw [Kelvin.inv,map_inv₀,starRingEnd_self_apply]
  rw [← div_eq_mul_inv,div_eq_iff hne,add_mul,div_mul_cancel₀ _ hne]
  unfold a
  field_simp
  ring

end UniqueCFT.Entropy.Sweep
end
