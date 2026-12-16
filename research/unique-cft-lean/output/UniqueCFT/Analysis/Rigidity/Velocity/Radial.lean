module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! A first-order increasing velocity may be chosen at every point
with error arbitrarily small relative to the radius of that point.
This gives estimates independent of the length of a separated chain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter Metric
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {ε : ℝ} {x y u v : E}

def Near (F : E → ℝ) (ε : ℝ) (x u : E) : Prop :=
  ‖u-x‖ ≤ ε*‖x‖ ∧ 0 ≤ fderiv ℝ F x u

theorem Near.size (h : Near F ε x u) : ‖u‖ ≤ (1+ε)*‖x‖ := by
  have ht := norm_add_le (u-x) x
  rw [sub_add_cancel] at ht
  linarith only [h.1,ht]

theorem Near.rate (h : Near F ε x u) : (1-ε)*‖x‖^2 ≤ ⟪x,u⟫ := by
  have ht := (abs_real_inner_le_norm x _).trans
    (mul_le_mul_of_nonneg_left h.1 (norm_nonneg _))
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at ht
  linarith only [(abs_le.mp ht).1]

theorem Near.step (hx : Near F ε x u) (hy : Near F ε y v) :
    ‖y-x‖^2 - ε*(‖x‖+‖y‖)*‖y-x‖ ≤ ⟪y-x,v-u⟫ := by
  have hb := (norm_sub_le (v-y) (u-x)).trans (add_le_add hy.1 hx.1)
  have ht := (abs_real_inner_le_norm (y-x) _).trans
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  rw [show v-y-(u-x) = v-u-(y-x) by abel,inner_sub_right,
    real_inner_self_eq_norm_sq] at ht
  linarith only [(abs_le.mp ht).1]

variable [FiniteDimensional ℝ E]

theorem near_radial (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) :
    ∃ U : E → E, ∀ᶠ x in 𝓝 (0:E), Near F ε x (U x) := by
  obtain ⟨C,_,ha⟩ := Ball.affine hF hz hn hε
  have ht : Tendsto (fun x : E => ((0:E),‖x‖)) (𝓝 0) (𝓝 0) := by
    simpa [show (0:E × ℝ) = ((0:E),(0:ℝ)) by rfl] using ((continuous_const (y := (0:E))).prodMk
      (continuous_norm (E := E))).tendsto 0
  let S := {x : E | ∃ u, Near F ε x u}
  have hs : ∀ᶠ x in 𝓝 (0:E), x ∈ S := by
    filter_upwards [ht.eventually ha] with x hx
    by_cases hx0 : x = 0
    · exact ⟨0,by simp [Near,hx0]⟩
    obtain ⟨u,hu,k,hk,hg⟩ := hx (norm_pos_iff.mpr hx0)
    have hu0 : u = 0 := norm_le_zero_iff.mp (by simpa using hu.1)
    obtain ⟨v,hv,_,he⟩ := (hg x (by simp)).1
    have hk0 := zero_lt_one.trans_le hk.1
    refine ⟨k⁻¹ • v,?_,?_⟩
    · have hs' : ‖v-k • x‖ ≤ ε*‖x‖ := by simpa [hu0] using he
      rw [show k⁻¹ • v-x = k⁻¹ • (v-k • x) by
        rw [smul_sub,inv_smul_smul₀ hk0.ne'],norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hk0)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hk.1)).trans hs'
    · rw [map_smul,smul_eq_mul]
      exact mul_nonneg (inv_pos.mpr hk0).le hv.2.2
  classical
  refine ⟨fun x => if h : x ∈ S then Classical.choose h else 0,?_⟩
  filter_upwards [hs] with x hx
  rw [dite_eq_left hx]
  exact Classical.choose_spec hx

theorem separated_path (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x)
    (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∃ S ∈ 𝓝 (0:E), ∃ V : E → E,
      (∀ x ∈ S, ‖V x‖ ≤ (1+ε)*‖x‖ ∧
        ⟪x,V x⟫ ≤ -‖x‖^2/2 ∧ fderiv ℝ F x (V x) ≤ 0) ∧
      ∀ x ∈ S, ∀ y ∈ S, 2*ε*(‖x‖+‖y‖) ≤ ‖y-x‖ →
        ⟪y-x,V y-V x⟫ ≤ -‖y-x‖^2/2 := by
  obtain ⟨U,h⟩ := near_radial hF hz hn hε
  refine ⟨{x | Near F ε x (U x)},h,fun x => -U x,?_,?_⟩
  · intro x hx
    change Near F ε x (U x) at hx
    rw [norm_neg,inner_neg_right,map_neg]
    refine ⟨hx.size,?_,neg_nonpos.mpr hx.2⟩
    linarith only [hx.rate,mul_le_mul_of_nonneg_right he (sq_nonneg ‖x‖)]
  · intro x hx y hy hd
    change Near F ε x (U x) at hx
    change Near F ε y (U y) at hy
    rw [← neg_sub',inner_neg_right]
    linarith only [hx.step hy,mul_le_mul_of_nonneg_right hd (norm_nonneg (y-x))]

end UniqueCFT.Rigidity.Velocity
end
