module

public import UniqueCFT.Conformal.Pressure.Split.Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The imaginary parts of the four real-time characteristic
functions satisfy an exact cancellation up to products of displacements.
No domain or energy assumption is used here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {A : TubeAxis H} {U : Flow (Motion H)} {Ω v : H}
namespace Square

variable (p : Square M v) (u : Motion H)

theorem crossing (hs : conjugate u M ≤ M) :
    ⟪p.a,u p.a⟫_ℂ = ⟪star p.X (u.symm p.w), u.symm (p.Y (u v))⟫_ℂ := by
  have he : u.conjStarAlgEquiv p.X ∈ M :=
    hs (mem_conjugate.mpr ((u.conjStarAlgEquiv.symm_apply_apply p.X).symm ▸ p.left))
  have h := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp p.right _ he) (u v)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply] at h
  calc
    _ = ⟪star p.Y p.w, u p.a⟫_ℂ := by rw [p.Yw]
    _ = ⟪p.w, p.Y (u p.a)⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪p.w, u (p.X (u.symm (p.Y (u v))))⟫_ℂ := by rw [h]
    _ = _ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
        LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]

private def dx := star p.X (u.symm p.w - p.w)
private def dy := p.Y (u v - v)

private theorem expand (hs : conjugate u M ≤ M) :
    ⟪p.a,u p.a⟫_ℂ = ⟪u p.b,p.b⟫_ℂ + (⟪p.w,u p.w⟫_ℂ - ⟪p.w,p.w⟫_ℂ) +
      (⟪v,u v⟫_ℂ - ⟪v,v⟫_ℂ) + (⟪p.dx u,u.symm p.b - p.b⟫_ℂ +
      ⟪u p.b - p.b,p.dy u⟫_ℂ + ⟪p.dx u,u.symm (p.dy u)⟫_ℂ) := by
  have ha : star p.X (u.symm p.w) = p.b + p.dx u := by
    rw [dx, map_sub, p.Xw, add_sub_cancel]
  have hb : p.Y (u v) = p.b + p.dy u := by
    rw [dy, map_sub, b, add_sub_cancel]
  have hc : ⟪p.dx u,p.b⟫_ℂ = ⟪p.w,u p.w⟫_ℂ - ⟪p.w,p.w⟫_ℂ := by
    rw [dx, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      inner_sub_left, LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
  have hd : ⟪p.b,p.dy u⟫_ℂ = ⟪v,u v⟫_ℂ - ⟪v,v⟫_ℂ := by
    rw [dy, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      p.Yb, inner_sub_right]
  rw [p.crossing u hs, ha, hb, map_add, inner_add_left, inner_add_right,
    inner_add_right, inner_sub_right, inner_sub_left, hc, hd,
    ← LinearIsometryEquiv.inner_map_eq_flip, ← LinearIsometryEquiv.inner_map_eq_flip]
  ring

omit [CompleteSpace H] in
private theorem im_self (x : H) : (⟪x,x⟫_ℂ).im = 0 := by
  have he := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) x x)
  rw [Complex.conj_im] at he
  exact neg_eq_self.mp he

omit [CompleteSpace H] in
private theorem inv_dist (x : H) : ‖u.symm x - x‖ = ‖u x - x‖ := by
  rw [← u.norm_map (u.symm x - x), map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]

/-- Uniform estimate at one positive time. -/
theorem phase_error (hs : conjugate u M ≤ M) :
    |(⟪p.a,u p.a⟫_ℂ).im + (⟪p.b,u p.b⟫_ℂ).im -
      ((⟪v,u v⟫_ℂ).im + (⟪p.w,u p.w⟫_ℂ).im)| ≤
    ‖u p.w - p.w‖ * ‖u p.b - p.b‖ + ‖u p.b - p.b‖ * ‖u v - v‖ +
      ‖u p.w - p.w‖ * ‖u v - v‖ := by
  have hx : ‖p.dx u‖ ≤ ‖u p.w - p.w‖ := (star_le p.hX _).trans_eq (inv_dist u p.w)
  have hy : ‖p.dy u‖ ≤ ‖u v - v‖ := p.hY _
  have h₁ := (Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) (p.dx u) (u.symm p.b - p.b))
  rw [inv_dist] at h₁
  have h₂ := (Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) (u p.b - p.b) (p.dy u))
  have h₃ := (Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) (p.dx u) (u.symm (p.dy u)))
  rw [LinearIsometryEquiv.norm_map] at h₃
  have he := congrArg Complex.im (p.expand u hs)
  have hi := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (u p.b) p.b)
  rw [Complex.conj_im] at hi
  simp only [Complex.add_im, Complex.sub_im, im_self, ← hi] at he
  have hw := add_le_add
    (add_le_add (h₁.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
      (h₂.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))))
    (h₃.trans (mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _)))
  apply abs_le.mpr
  constructor <;> linarith only [he, hw, neg_le_abs (⟪p.dx u,u.symm p.b - p.b⟫_ℂ).im,
    neg_le_abs (⟪u p.b - p.b,p.dy u⟫_ℂ).im, neg_le_abs (⟪p.dx u,u.symm (p.dy u)⟫_ℂ).im,
    le_abs_self (⟪p.dx u,u.symm p.b - p.b⟫_ℂ).im, le_abs_self (⟪u p.b - p.b,p.dy u⟫_ℂ).im,
    le_abs_self (⟪p.dx u,u.symm (p.dy u)⟫_ℂ).im]

end Square
end UniqueCFT.Entropy.Pressure
end

