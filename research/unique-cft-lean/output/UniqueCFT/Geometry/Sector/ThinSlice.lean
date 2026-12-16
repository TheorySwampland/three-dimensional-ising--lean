module

public import UniqueCFT.Geometry.Sector.Prior
public import UniqueCFT.Geometry.Sector.Constant
public import UniqueCFT.Geometry.Pulse.Slice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A global spacelike graph that is slightly above the future light
cone wherever a given bounded region can see it. Causal shadows of that
region lie in a short depth cap or a thin vertical tube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Filter Set
open scoped Topology

variable {c a b : ℝ} {p q : Point} {F : Profile}

open Pulse

variable {R δ : ℝ}

def thinSlice (R : ℝ) (hδ : δ ∈ Ioc (0 : ℝ) 1) : Slice where
  height z := 2*R*δ + (1-δ)*‖z‖
  speed := ⟨1-δ,sub_nonneg.mpr hδ.2⟩
  strict := show 1-δ < 1 from sub_lt_self _ hδ.1
  lip := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    change dist (2*R*δ + (1-δ)*‖x‖) (2*R*δ + (1-δ)*‖y‖) ≤ (1-δ) * dist x y
    rw [Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hδ.2),dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (sub_nonneg.mpr hδ.2)

def innerCone (F : Profile) (R δ : ℝ) : Set Point :=
  cone F ∩ {p | time p < R ∧ ‖position p‖ + 2*R*δ < time p}

theorem open_innerCone (F : Profile) (R δ : ℝ) : IsOpen (innerCone F R δ) :=
  (isOpen_cone _).inter ((isOpen_lt continuous_time continuous_const).inter
    (isOpen_lt (continuous_position.norm.add continuous_const) continuous_time))

theorem thin_earlier (hδ : δ ∈ Ioc (0 : ℝ) 1) (hp : p ∈ innerCone F R δ)
    (hq : q ∈ (thinSlice R hδ).graph) (hs : ¬ spacelike p q) :
    time q < time p ∧ ‖position q‖ < 2*R := by
  have he : 2*R*δ + (1-δ)*‖position q‖ = time q := hq
  have hn : ‖position q‖ ≤ ‖position p‖ + |time p-time q| := by
    rw [spacelike_dist,not_lt,dist_eq_norm] at hs
    linarith only [neg_le_abs (‖position p‖-‖position q‖),
      abs_norm_sub_norm_le (position p) (position q),hs]
  have ht : time q < time p := by
    by_contra! h
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hn
    linarith only [hp.2.2,he,hn,mul_nonneg hδ.1.le (norm_nonneg (position q))]
  rw [abs_of_pos (sub_pos.mpr ht)] at hn
  have hr := (norm_nonneg _).trans_lt ((cone_future hp.1).trans hp.2.1)
  have hv : 0 ≤ time q := by
    rw [← he]
    exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two hr.le) hδ.1.le)
      (mul_nonneg (sub_nonneg.mpr hδ.2) (norm_nonneg _))
  exact ⟨ht,by linarith only [hn,hv,cone_future hp.1,hp.2.1]⟩

theorem thin_shadow (ha : 0 < a) (hb : 0 < b) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hh : (2*R)^2*δ < a*b) (hp : p ∈ innerCone F R δ)
    (hq : q ∈ (thinSlice R hδ).graph) (hs : ¬ spacelike p q) :
    q ∈ cone (const a⁻¹) ∪ sector F b := by
  obtain ⟨ht,hn⟩ := thin_earlier hδ hp hq hs
  have he : 2*R*δ + (1-δ)*‖position q‖ = time q := hq
  have hr : ‖position q‖ < time q := by
    linarith only [he,mul_lt_mul_of_pos_right hn hδ.1]
  have hc := cone_of_causal hp.1 hr ht.le hs
  rcases lt_or_ge (height 0 q) b with h|h
  · exact .inr ⟨hc,h⟩
  left
  have hd := cone_depth hc
  rw [mem_cone_const (inv_pos.mpr ha),inv_inv]
  refine ⟨hd,cone_height hc,lt_of_mul_lt_mul_right ?_ hb.le⟩
  have heq : depth 0 q * height 0 q = (time q - ‖position q‖)*(time q + ‖position q‖) := by
    rw [mul_comm (time q - ‖position q‖),← sq_sub_sq, height,mul_sub,mul_div_cancel₀ _ hd.ne',
      Complex.sq_norm,Complex.normSq_apply]
    unfold depth time position
    dsimp only
    ring
  apply (mul_le_mul_of_nonneg_left h hd.le).trans_lt
  rw [heq]
  have hv : time q - ‖position q‖ ≤ 2*R*δ := by
    linarith only [he,mul_nonneg hδ.1.le (norm_nonneg (position q))]
  have hw : time q + ‖position q‖ ≤ 2*R := by linarith only [hp.2.1,ht,hr]
  have hr' := (norm_nonneg _).trans hr.le
  have hv' := (sub_nonneg.mpr hr.le).trans hv
  exact (mul_le_mul hv hw (add_nonneg hr' (norm_nonneg _)) hv').trans_lt
    (by linarith only [hh])

end UniqueCFT.Geometry.Sector
end
