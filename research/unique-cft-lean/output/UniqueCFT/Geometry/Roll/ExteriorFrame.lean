module

public import UniqueCFT.Geometry.Roll.ForwardMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed inversion with pole far outside the swept regions turns
the backward disk step into a translation followed by a similarity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Filter
open scoped Topology

def frame (z : ℂ) := 1/(z+32)
def skew (y : ℝ) (z : ℂ) := (1+32*y)*(z+32)/(1-y*z)-32
def a (y : ℝ) := (1-y^2)/(1+32*y)^2
def b (y : ℝ) := 32*a y - (32+y)/(1+32*y)
def u (y : ℝ) := y/(1+32*y)

variable {y : ℝ} {z : ℂ} {T : Set ℂ}

theorem frame_den (hz : z ∈ closedBall (0:ℂ) 30) : z+32 ≠ 0 := by
  intro he
  have hh := mem_closedBall_zero_iff.mp hz
  rw [eq_neg_of_add_eq_zero_left he,norm_neg] at hh
  norm_num at hh

private theorem frame_den' (hz : z ∈ closedBall (0:ℂ) 20) : z+32 ≠ 0 :=
  frame_den (closedBall_subset_closedBall (by norm_num) hz)

private theorem y_den (hy : y ∈ Ioo 0 (1/65536)) : 1+32*(y:ℂ) ≠ 0 := by
  have hp := hy.1
  exact_mod_cast (by positivity : 1+32*y ≠ 0)

private theorem skew_lower (hy : y ∈ Ioo 0 (1/65536)) (hz : z ∈ closedBall (0:ℂ) 20) :
    1/2 ≤ ‖1-(y:ℂ)*z‖ := by
  have hh := norm_add_le (1-(y:ℂ)*z) ((y:ℂ)*z)
  rw [sub_add_cancel,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy.1] at hh
  linarith only [hh,mul_le_mul hy.2.le (mem_closedBall_zero_iff.mp hz)
    (norm_nonneg _) (by norm_num)]

theorem skew_den (hy : y ∈ Ioo 0 (1/65536)) (hz : z ∈ closedBall (0:ℂ) 20) :
    1-(y:ℂ)*z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (skew_lower hy hz))

theorem frame_skew (hy : y ∈ Ioo 0 (1/65536)) (hz : z ∈ closedBall (0:ℂ) 20) :
    frame (skew y z) = frame z - u y := by
  have h₁ := y_den hy
  have h₂ := frame_den' hz
  have h₃ := skew_den hy hz
  simp only [frame,skew,u,sub_add_cancel,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  field_simp
  ring

theorem affine_skew (hy : y ∈ Ioo 0 (1/65536)) (hz : z ∈ closedBall (0:ℂ) 20) :
    a y • skew y z + (b y:ℂ) = g (-y) z := by
  have h₁ := y_den hy
  have h₂ := skew_den hy hz
  simp only [a,skew,b,g,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_sub,
    neg_mul,← sub_eq_add_neg]
  field_simp
  ring_nf
  have hk : 1+(y:ℂ)*64+(y:ℂ)^2*1024 ≠ 0 := by
    rw [show 1+(y:ℂ)*64+(y:ℂ)^2*1024 = (1+32*(y:ℂ))^2 by ring]
    exact pow_ne_zero _ h₁
  field_simp [hk]
  ring

theorem skew_bound (hy : y ∈ Ioo 0 (1/65536)) (ht : T ⊆ closedBall 0 20) :
    skew y '' T ⊆ closedBall 0 30 := by
  rintro _ ⟨z,hz,rfl⟩
  have h := ht hz
  have hn := mem_closedBall_zero_iff.mp h
  have hk : ‖z+32‖ ≤ 52 := (norm_add_le _ _).trans (by norm_num; linarith only [hn])
  have hs : skew y z - z = (y:ℂ)*(z+32)^2/(1-(y:ℂ)*z) := by
    have hd := skew_den hy h
    unfold skew
    field_simp
    ring
  have hb : ‖skew y z-z‖ ≤ 10 := by
    rw [hs,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy.1,
      div_le_iff₀ (norm_pos_iff.mpr (skew_den hy h))]
    linarith only [skew_lower hy h,mul_le_mul hy.2.le (pow_le_pow_left₀ (norm_nonneg _) hk 2)
      (sq_nonneg _) (by norm_num)]
  exact mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add _ z).trans (by linarith only [hb,hn]))

theorem a_pos (hy : y ∈ Ioo 0 (1/65536)) : 0 < a y := by
  have hp := hy.1
  exact div_pos (unit_gap (by rw [abs_of_pos hp]; linarith only [hy.2])) (by positivity)

theorem a_limit : Tendsto a (𝓝[>] 0) (𝓝 1) := by
  have hc : ContinuousAt a 0 := by unfold a; fun_prop (disch := norm_num)
  simpa [a] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem b_limit : Tendsto b (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt b 0 := by unfold b a; fun_prop (disch := norm_num)
  simpa [b,a] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem u_limit : Tendsto u (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt u 0 := by unfold u; fun_prop (disch := norm_num)
  simpa [u] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

theorem skew_open (hy : y ∈ Ioo 0 (1/65536)) (ho : IsOpen T)
    (ht : T ⊆ closedBall 0 20) : IsOpen (skew y '' T) := by
  have ha := a_pos hy
  have hg := g_open_window (x := -y)
    (by rw [abs_neg,abs_of_pos hy.1]; linarith only [hy.2]) ho
    (fun _ hz => by simpa [sub_eq_add_neg] using skew_den hy (ht hz))
  have he : skew y '' T = (fun z : ℂ => a y • z + (b y:ℂ)) ⁻¹' (g (-y) '' T) := by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z,hz,(affine_skew hy (ht hz)).symm⟩
    · rintro ⟨z,hz,he⟩
      rw [← affine_skew hy (ht hz)] at he
      exact ⟨z,hz,(smul_right_injective ℂ ha.ne') (add_right_cancel he)⟩
  rw [he]
  exact hg.preimage (by fun_prop)

theorem frame_open (ho : IsOpen T) (ht : T ⊆ closedBall 0 30) : IsOpen (frame '' T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have he : frame z ≠ 0 := div_ne_zero one_ne_zero (frame_den (ht hz))
  have hc : ContinuousAt (fun w : ℂ => 1/w-32) (frame z) := by fun_prop (disch := exact he)
  have hd := hc.tendsto
  change Tendsto (fun w : ℂ => 1/w-32) (𝓝 (frame z)) (𝓝 (1/frame z-32)) at hd
  rw [show 1/frame z-32 = z by simp [frame]] at hd
  filter_upwards [hd.eventually (ho.eventually_mem hz)] with w hw
  exact ⟨_,hw,by simp [frame]⟩

end UniqueCFT.Geometry.Roll
end
