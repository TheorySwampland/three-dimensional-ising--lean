module

public import UniqueCFT.Entropy.Roll.Physical
public import UniqueCFT.Entropy.Curve.Frame
public import UniqueCFT.Geometry.Roll.ForwardMap

/-! Tangent coordinates at the first disk of the rolling arc. The
old disk has radius one and later disks move to the right. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Real Set Metric ArcLoop Geometry.Roll
open Geometry (planeReading planeReading_eq conditional)

namespace Front

variable {S : Finset Site → ℝ} {M D ρ d a b s θ k κ : ℝ} {U V : Set ℂ}

def tangent (D a : ℝ) :=
  let θ := Circle.exp (-(π/2)-a)
  Curve.frame θ (rotation θ (orbit D a))

def coord (D ρ a : ℝ) (z : ℂ) := ρ⁻¹ • tangent D a z

def place (D ρ a : ℝ) (U : Set ℂ) := tangent D a ⁻¹' magnify ρ U

theorem place_iff (hr : 0 < ρ) {z : ℂ} : z ∈ place D ρ a U ↔ coord D ρ a z ∈ U := by
  constructor
  · rintro ⟨y,hy,he⟩
    rw [coord, ← show ρ • y = tangent D a z from he, inv_smul_smul₀ hr.ne']
    exact hy
  · exact fun h => ⟨_,h,smul_inv_smul₀ hr.ne' _⟩

theorem place_mono (h : U ⊆ V) : place D ρ a U ⊆ place D ρ a V :=
  preimage_mono (image_mono h)

theorem window_place (hr : 0 < ρ) (D a : ℝ) (h : Window U) :
    Window (place D ρ a U) := Curve.frame_window _ _ (h.magnify hr)

theorem tangent_center (D a θ : ℝ) : tangent D a (orbit D θ) = center D (a-θ) := by
  dsimp only [tangent,Curve.frame]
  rw [turn,turn,sub_add_cancel,show -(π/2)-a+θ = -(π/2+(a-θ)) by ring]
  apply Complex.ext <;>
    simp only [Complex.sub_re,Complex.sub_im,orbit_re,orbit_im,cos_neg,sin_neg,cos_add,sin_add,
      cos_pi_div_two,sin_pi_div_two,Geometry.Roll.center] <;> ring

theorem tangent_dist (hr : 0 < ρ) (hd : D = ρ*d) (a θ : ℝ) (z : ℂ) :
    dist z (orbit D θ) = ρ * dist (coord D ρ a z) (center d (a-θ)) := by
  have hi : Isometry (tangent D a) := Curve.frame_isometry _ _
  have he : center D (a-θ) = ρ • center d (a-θ) := by
    rw [hd]
    apply Complex.ext <;> simp [Geometry.Roll.center] <;> ring
  rw [← hi.dist_eq z (orbit D θ), tangent_center, he]
  have hz : ρ • coord D ρ a z = tangent D a z := smul_inv_smul₀ hr.ne' _
  conv_lhs => rw [← hz,dist_smul₀,norm_eq_abs,abs_of_pos hr]

theorem mem_placed_disk (hr : 0 < ρ) (D a : ℝ) :
    place D ρ a (ball 0 1) = ball (orbit D a) ρ := by
  ext z
  have h := tangent_dist hr (D := D) (d := D/ρ) (by field_simp) a a z
  rw [sub_self,center_zero] at h
  rw [place_iff hr,mem_ball,mem_ball,h]
  exact (mul_lt_mul_iff_right₀ hr).symm.trans (by rw [mul_one])

theorem placed_history (hr : 0 < ρ) (hd : D = ρ*d) (a : ℝ) :
    place D ρ a (sweep d a) = region D ρ 0 a := by
  ext z
  rw [place_iff hr,mem]
  constructor
  · rintro ⟨θ,hθ,hz⟩
    refine ⟨a-θ,⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩,?_⟩
    rw [tangent_dist hr hd a,sub_sub_cancel]
    exact (mul_lt_mul_of_pos_left hz hr).trans_eq (mul_one _)
  · rintro ⟨θ,hθ,hz⟩
    refine ⟨a-θ,⟨sub_nonneg.mpr hθ.2,sub_le_self _ hθ.1⟩,?_⟩
    rw [tangent_dist hr hd a] at hz
    exact (mul_lt_mul_iff_right₀ hr).mp (hz.trans_eq (mul_one _).symm)

theorem tangent_average (hs : TranslationInvariant S) (D a : ℝ) (hu : Window U) :
    planeReading S (tangent D a ⁻¹' U) = planeReading S U := by
  have hi : Window (tangent D a ⁻¹' U) := Curve.frame_window _ _ hu
  rw [planeReading_eq hi,planeReading_eq hu]
  let θ := Circle.exp (-(π/2)-a)
  apply average_rigid hs hu hi (-(rotation θ (orbit D a))) θ
  intro z
  rw [mem_preimage, add_comm, ← sub_eq_add_neg]
  rfl

theorem tangent_conditional (hs : TranslationInvariant S) (D a : ℝ) (hr : 0 < ρ)
    (hu : Window U) (hv : Window V) :
    conditional (planeReading S) (ball (orbit D a) ρ) (place D ρ a U) (place D ρ a V) =
      conditional (planeReading S) (ball 0 ρ) (magnify ρ U) (magnify ρ V) := by
  have hb : ball (orbit D a) ρ = tangent D a ⁻¹' ball 0 ρ := by
    have hi : Isometry (tangent D a) := Curve.frame_isometry _ _
    have he : tangent D a (orbit D a) = 0 := by rw [tangent_center,sub_self,center_zero]
    simpa only [he] using (hi.preimage_ball (orbit D a) ρ).symm
  have hw := window_ball 0 ρ
  have h₁ := hu.magnify hr
  have h₂ := hv.magnify hr
  rw [hb,place,place,conditional,conditional,← preimage_union,← preimage_union,← preimage_union,
    tangent_average hs _ _ (hw.union h₁),tangent_average hs _ _ (hw.union h₂),
    tangent_average hs _ _ hw,tangent_average hs _ _ ((hw.union h₁).union h₂)]

end Front
end UniqueCFT.Entropy.Sweep.Roll
end
