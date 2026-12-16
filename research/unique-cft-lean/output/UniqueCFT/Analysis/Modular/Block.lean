module

public import UniqueCFT.Analysis.Modular.Power
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Blocks of an orthogonal projection onto a closed operator graph.
The estimates hold for a closed relation. The two conditions excluding
vertical vectors are used only to rule out eigenvalue one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Block

open Filter
open scoped InnerProductSpace Topology

abbrev Pair (E : Type*) := WithLp 2 (E × E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def pair (x y : E) : Pair E := WithLp.toLp 2 (x,y)

def left : E →L[ℂ] Pair E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ E E)

def right : E →L[ℂ] Pair E :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ E E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ E E)

variable (G : ClosedSubmodule ℂ (Pair E))

def projection := G.toSubmodule.starProjection

def a : E →L[ℂ] E := (WithLp.fstL 2 ℂ E E).comp ((projection G).comp left)
def b : E →L[ℂ] E := (WithLp.sndL 2 ℂ E E).comp ((projection G).comp left)
def c : E →L[ℂ] E := (WithLp.fstL 2 ℂ E E).comp ((projection G).comp right)
def d : E →L[ℂ] E := (WithLp.sndL 2 ℂ E E).comp ((projection G).comp right)

theorem proj_left (x : E) : projection G (pair x 0) = pair (a G x) (b G x) := rfl
theorem proj_right (x : E) : projection G (pair 0 x) = pair (c G x) (d G x) := rfl

theorem proj_pair (x y : E) :
    projection G (pair x y) = pair (a G x + c G y) (b G x + d G y) := by
  have he (x y : E) : pair x y = pair x 0 + pair 0 y := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective
    simp [pair]
  conv_lhs => rw [he]
  rw [map_add, proj_left, proj_right]
  rfl

theorem proj_mem (u : Pair E) : projection G u ∈ G := Submodule.starProjection_apply_mem _ _

theorem proj_symm (x y : Pair E) :
    ⟪projection G x, y⟫_ℂ = ⟪x, projection G y⟫_ℂ :=
  G.toSubmodule.inner_starProjection_left_eq_right x y

omit [CompleteSpace E] in
theorem inner_pair (x y u v : E) :
    ⟪pair x y, pair u v⟫_ℂ = ⟪x, u⟫_ℂ + ⟪y, v⟫_ℂ := rfl

theorem a_symm : IsSelfAdjoint (a G) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  simpa only [proj_left, inner_pair, inner_zero_left, inner_zero_right, add_zero] using!
    proj_symm G (pair x 0) (pair y 0)

theorem d_symm : IsSelfAdjoint (d G) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  simpa only [proj_right, inner_pair, inner_zero_left, inner_zero_right, zero_add] using!
    proj_symm G (pair 0 x) (pair 0 y)

theorem star_b : star (b G) = c G := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simpa only [proj_left, proj_right, inner_pair, inner_zero_left, inner_zero_right, add_zero,
    zero_add] using (proj_symm G (pair 0 x) (pair y 0)).symm

theorem d_mul_b : d G * b G = b G * (1 - a G) := by
  apply ContinuousLinearMap.ext
  intro x
  have h := proj_mem G (pair x 0)
  rw [proj_left] at h
  have he : projection G (pair (a G x) (b G x)) = pair (a G x) (b G x) :=
    Submodule.starProjection_eq_self_iff.mpr h
  rw [proj_pair] at he
  have hh : b G (a G x) + d G (b G x) = b G x := congrArg WithLp.snd he
  rw [mul_apply_eq_comp, mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]
  exact eq_sub_of_add_eq' hh

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
theorem norm_pair (x y : E) : ‖pair x y‖^2 = ‖x‖^2 + ‖y‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

theorem proj_firm (x y : E) :
    ‖projection G (pair x y)‖^2 + ‖pair x y - projection G (pair x y)‖^2 = ‖pair x y‖^2 := by
  let u := pair x y
  have hz : ⟪u - projection G u, projection G u⟫_ℂ = 0 :=
    Submodule.starProjection_inner_eq_zero u _ (proj_mem G u)
  have he := norm_add_sq (𝕜 := ℂ) (u - projection G u) (projection G u)
  rw [sub_add_cancel, hz, map_zero, mul_zero, add_zero] at he
  change ‖projection G u‖^2 + ‖u - projection G u‖^2 = _
  rw [add_comm]
  exact he.symm

theorem first_estimate (x : E) :
    ‖a G x‖^2 + ‖x - a G x‖^2 + 2 * ‖b G x‖^2 = ‖x‖^2 := by
  have he := proj_firm G x 0
  rw [proj_left, show pair x 0 - pair (a G x) (b G x) =
    pair (x - a G x) (-b G x) by apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective; simp [pair]] at he
  simp only [norm_pair, norm_neg, norm_zero] at he
  linarith

theorem second_estimate (x : E) :
    ‖d G x‖^2 + ‖x - d G x‖^2 + 2 * ‖c G x‖^2 = ‖x‖^2 := by
  have he := proj_firm G 0 x
  rw [proj_right, show pair 0 x - pair (c G x) (d G x) =
    pair (-c G x) (x - d G x) by apply (WithLp.prodContinuousLinearEquiv 2 ℂ E E).injective; simp [pair]] at he
  simp only [norm_pair, norm_neg, norm_zero] at he
  linarith

theorem first_decay (h : ∀ x, pair x 0 ∈ Gᗮ → x = 0) (x : E) :
    Tendsto (fun n : ℕ => ((1 - a G)^n) x) atTop (𝓝 0) := by
  have hf : Firm (a G) := fun y => by linarith [first_estimate G y, sq_nonneg ‖b G y‖]
  apply hf.sub.tendsto_zero ((IsSelfAdjoint.one _).sub (a_symm G))
  intro y hy
  rw [sub_apply, one_apply_eq_self, sub_eq_self] at hy
  have he := first_estimate G y
  rw [hy, norm_zero, sub_zero] at he
  have hb : b G y = 0 := norm_eq_zero.mp (by nlinarith)
  apply h
  apply (Submodule.starProjection_apply_eq_zero_iff G.toSubmodule).mp
  rw [show G.toSubmodule.starProjection = projection G by rfl, proj_left, hy, hb]
  rfl

theorem second_decay (h : ∀ x, pair 0 x ∈ G → x = 0) (x : E) :
    Tendsto (fun n : ℕ => (d G^n) x) atTop (𝓝 0) := by
  have hf : Firm (d G) := fun y => by linarith [second_estimate G y, sq_nonneg ‖c G y‖]
  apply hf.tendsto_zero (d_symm G)
  intro y hy
  have he := second_estimate G y
  rw [hy, sub_self, norm_zero] at he
  have hc : c G y = 0 := norm_eq_zero.mp (by nlinarith)
  apply h
  simpa only [proj_right, hc, hy] using proj_mem G (pair 0 y)

end UniqueCFT.Modular.Block
end
