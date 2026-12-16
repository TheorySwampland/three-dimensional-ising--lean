module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallCloud
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Compatibility with one sample point is a compact convex
condition on the proposed center velocity and common scalar rate.
The auxiliary velocity of the sample is eliminated by projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C ε r a b : ℝ} {x y v w : E}

private theorem mix_bound {s t c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1)
    (hs : s ≤ c) (ht : t ≤ c) : a*s+b*t ≤ c :=
  (add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)).trans_eq
    (by rw [← add_mul,he,one_mul])

private theorem mix_norm {c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1)
    (hv : ‖v‖ ≤ c) (hw : ‖w‖ ≤ c) : ‖a • v + b • w‖ ≤ c := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
  exact mix_bound ha hb he hv hw

theorem Motion.mix (hv : Motion F C x v) (hw : Motion F C x w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) : Motion F C x (a • v + b • w) := by
  refine ⟨mix_norm ha hb he hv.1 hw.1,?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact mix_bound ha hb he hv.2.1 hw.2.1
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact mix_bound ha hb he hv.2.2 hw.2.2

def compatible (F : E → ℝ) (C ε r : ℝ) (x y : E) : Set (E × ℝ) :=
  {u | Center F C x u ∧ Fitted F C ε r x y u}

theorem compatible_convex (F : E → ℝ) (C ε r : ℝ) (x y : E) :
    Convex ℝ (compatible F C ε r x y) := by
  rintro u ⟨⟨hu,hi⟩,v,hv,hv',hv''⟩ t ⟨⟨ht,hj⟩,w,hw,hw',hw''⟩ a b ha hb he
  refine ⟨⟨hu.mix ht ha hb he,convex_Icc _ _ hi hj ha hb he⟩,a • v + b • w,
    hv.mix hw ha hb he,?_,?_⟩
  · simp only [Prod.fst_add,Prod.smul_fst]
    rw [show a • v + b • w - (a • u.1 + b • t.1) =
      a • (v-u.1) + b • (w-t.1) by module]
    exact hv'.mix hw' ha hb he
  simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd]
  rw [show a • v + b • w - (a • u.1 + b • t.1) +
      (a • u.2 + b • t.2) • (y-x) =
      a • (v-u.1+u.2 • (y-x)) + b • (w-t.1+t.2 • (y-x)) by
    rw [smul_eq_mul,smul_eq_mul,add_smul]
    module]
  exact mix_norm ha hb he hv'' hw''

theorem motion_closed {T : Type*} [TopologicalSpace T] (F : E → ℝ) (C : ℝ)
    (x : E) {u : T → E} (h : Continuous u) : IsClosed {z | Motion F C x (u z)} :=
  (isClosed_le h.norm (continuous_const (y := C*‖x‖))).inter
    ((isClosed_le ((continuous_const (y := x)).inner (𝕜 := ℝ) h)
      (continuous_const (y := -‖x‖^2))).inter
      (isClosed_le ((fderiv ℝ F x).continuous.comp h) (continuous_const (y := -F x))))

theorem compatible_compact [FiniteDimensional ℝ E] (F : E → ℝ) (C ε r : ℝ) (x y : E) :
    IsCompact (compatible F C ε r x y) := by
  let S : Set ((E × ℝ) × E) := {z | Center F C x z.1 ∧ Motion F C y z.2 ∧
    Motion F C (y-x) (z.2-z.1.1) ∧ ‖z.2-z.1.1+z.1.2 • (y-x)‖ ≤ ε*r}
  have hs : IsClosed S :=
    ((motion_closed F C x continuous_fst.fst).inter
      (isClosed_Icc.preimage continuous_fst.snd)).inter
      ((motion_closed F C y continuous_snd).inter
        ((motion_closed F C (y-x) (continuous_snd.sub continuous_fst.fst)).inter
          (isClosed_le ((continuous_snd.sub continuous_fst.fst).add
            (continuous_fst.snd.smul continuous_const)).norm continuous_const)))
  have hc : IsCompact S := by
    let := FiniteDimensional.proper ℝ E
    refine (((isCompact_closedBall (0:E) (C*‖x‖)).prod
      (isCompact_Icc (a := (1:ℝ)) (b := C))).prod
      (isCompact_closedBall (0:E) (C*‖y‖))).of_isClosed_subset hs ?_
    exact fun _ h => ⟨⟨by simpa only [mem_closedBall,dist_zero_right] using h.1.1.1,h.1.2⟩,
      by simpa only [mem_closedBall,dist_zero_right] using h.2.1.1⟩
  have he : compatible F C ε r x y = Prod.fst '' S := by
    ext u
    constructor
    · rintro ⟨h,v,hv⟩
      exact ⟨(u,v),⟨h,hv⟩,rfl⟩
    rintro ⟨⟨u,v⟩,⟨h,hv⟩,rfl⟩
    exact ⟨h,v,hv⟩
  rw [he]
  exact hc.image continuous_fst

end UniqueCFT.Rigidity.Velocity.Ball
end
