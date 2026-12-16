module

public import UniqueCFT.Geometry.Sector.WingPrice
public import UniqueCFT.Geometry.Sector.WingHeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! After a single vanishing vertical translation, the entire finite
sheet fits inside every fixed enlargement of its limiting sector.
The translation depends on the angular support but not on the chosen
enlargement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse RayCut Set Filter
open scoped Topology

variable {R b M C κ : ℝ} {k : ℕ → ℝ} {F : Profile} {p : Point}

private theorem lift_angle (R d : ℝ) (p : Point) :
    (liftTurn R d p).2.1 / depth 0 (liftTurn R d p) = -p.2.1 / (R+p.2.2) := by
  rw [lift_depth]
  simp [liftTurn,turn]

private theorem lift_sector (hR : 0 < R) (hb : R < b) (hf : Fits 1 1 0 F)
    (hM : ∀ p ∈ domain R F, width R p.2.2 < |p.2.1| → |-p.2.1/(R+p.2.2)| < M)
    (hC : 0 < C) (hc : ∀ z : ℝ, |z| < M → ∀ y : ℝ,
      F y ≤ F z + (b-R)/(2*R) + C*(y-z)^2)
    (hk : κ*R < 1) (hv : 1 ≤ 2*R*κ)
    (hd : (1-κ*R)*(1+2*R*M^2) < 2*b-2*R)
    (hd' : C*((1-κ*R)*(1+2*R*M^2)) < 2*b) (hp : p ∈ patch R κ F) :
    liftTurn R ((1-κ*R)*(1+2*R*M^2)) p ∈ sector ((2*b)⁻¹ • F) (2*b) := by
  let d := (1-κ*R)*(1+2*R*M^2)
  have hs : 0 < depth 0 (liftTurn R d p) := by
    rw [lift_depth]; linarith only [(abs_lt.mp hp.2.1).1]
  rcases hp.1 with ⟨he,hx⟩|⟨hx,he⟩
  · have hd₀ : 0 < d := mul_pos (sub_pos.mpr hk) (by positivity)
    apply trace_mem hf hs (planar_height hp.2.1 hx he hd₀)
    rw [lift_depth]
    change R+p.2.2+(R-p.1+d) < _
    change d < _ at hd
    linarith only [hd,he]
  have hy := hM p hp.2 hx
  obtain ⟨hh,hw⟩ := swept_bounds hR hk hv hp.2.1 hx he hy
  refine thin_mem hf hc (mul_pos two_pos (hR.trans hb)) hs hh
    (hw.trans_lt (hd.trans (sub_lt_self _ (by positivity))))
    ((mul_le_mul_of_nonneg_left hw hC.le).trans_lt hd') ?_ ?_
  · rwa [lift_angle]
  rw [lift_angle,lift_depth,mul_add]
  have ht : R+p.2.2 < 2*R := by linarith only [(abs_lt.mp hp.2.1).2]
  have hε : 0 < (b-R)/(2*R) := div_pos (sub_pos.mpr hb) (by positivity)
  have ht' := mul_lt_mul_of_pos_right ht hε
  rw [mul_div_cancel₀ _ (by positivity : 2*R ≠ 0)] at ht'
  linarith only [hp.2.2,ht',hb]

theorem outer (hR : 0 < R) (hf : Fits 1 1 0 F) (ht : Trimmed 1 1 0 F)
    (hk : ∀ j, k j*R < 1) (hl : Tendsto k atTop (𝓝 R⁻¹)) :
    ∃ d : ℕ → Point, Tendsto d atTop (𝓝 0) ∧ ∀ b : ℝ, R < b → ∀ᶠ j in atTop,
      (fun p => turn R p + d j) '' patch R (k j) F ⊆ sector ((2*b)⁻¹ • F) (2*b) := by
  obtain ⟨M,hM⟩ := exists_angle_bound R ht
  let δ j := (1-k j*R)*(1+2*R*M^2)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [inv_mul_cancel₀ hR.ne',sub_self,zero_mul] using
      ((hl.mul_const R).const_sub 1).mul_const (1+2*R*M^2)
  have hv : ∀ᶠ j in atTop, 1 < 2*R*k j := by
    apply (hl.const_mul (2*R)).eventually
    exact lt_mem_nhds (by rw [mul_assoc,mul_inv_cancel₀ hR.ne',mul_one]; norm_num)
  refine ⟨fun j => (0,0,δ j), tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds hδ), fun b hb => ?_⟩
  have hε : 0 < (b-R)/(2*R) := div_pos (sub_pos.mpr hb) (by positivity)
  obtain ⟨C,hC,hc⟩ := quadratic_cover hf M hε
  have h₁ := hδ.eventually (gt_mem_nhds (by linarith : 0 < 2*b-2*R))
  have h₂ := (hδ.const_mul C).eventually (gt_mem_nhds (by linarith : C*0 < 2*b))
  filter_upwards [hv,h₁,h₂] with j hj h₃ h₄
  rintro _ ⟨p,hp,rfl⟩
  exact lift_sector hR hb hf hM hC hc (hk j) hj.le h₃ h₄ hp

end UniqueCFT.Geometry.Sector.Wing
end
