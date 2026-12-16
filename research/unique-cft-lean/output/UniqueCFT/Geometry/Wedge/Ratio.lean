module

public import UniqueCFT.Geometry.Wedge.Unbounded

/-!
# Ratios on a moving, possibly unbounded background

For a pair of nested null cuts only the modular ratio needs to be taken
to the limit. It is already constant as the background varies. This
uses the ordinary wedge paths alone, with no half-sided theorem on a
second background.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Modular H} {U : Flow (Motion H)} {M A B : VonNeumannAlgebra H}

theorem Path.base_change (h : Path D M A U) {W : Motion H} (hW : W D.vacuum = D.vacuum)
    (hc : ∀ t, Commute W (U t)) (hm : conjugate (U 1) (conjugate W M) = B) :
    Path D (conjugate W M) B U where
  fix := h.fix
  move := hm
  scale r hr t := by
    rw [D.covariant M W hW _ hr, mul_assoc, (hc _).inv_left.eq, ← mul_assoc, mul_assoc W,
      h.scale _ hr, ← mul_assoc, (hc _).eq]
    simp only [mul_assoc]

theorem Path.ratio_right (h : Path D M A U) {r : ℝ} (hr : 0 < r) :
    (D.boost M r)⁻¹ * D.boost A r = U (r⁻¹-1) := by
  apply mul_left_cancel (a := D.boost M r)
  rw [← mul_assoc, mul_inv_cancel, one_mul, h.ratio hr, h.scale _ hr,
    mul_sub, mul_inv_cancel₀ hr.ne', mul_one]

variable {f g : Profile} {S : System H}

theorem System.Exact.path (h : S.Exact f) (hg : Subquadratic g) (hc : Continuous g) :
    Path S.modular (S.net.cut g) (S.net.cut (f+g)) (S.flow f) := by
  let Q := S.flow (quad 1) 1
  let W := Q⁻¹ * S.flow (g+quad 1) 1
  have hq : Allowed (quad 1) := Allowed.parabolic one_pos 0 0
  have hh := hg.lift hc one_pos
  have hW : W S.modular.vacuum = S.modular.vacuum := by
    have h₁ : Q⁻¹ S.modular.vacuum = S.modular.vacuum := by
      unfold Q
      rw [← Flow.neg, (S.path hq).fix]
    simp only [W, LinearIsometryEquiv.coe_mul, Function.comp_apply, (S.path hh).fix, h₁]
  have hcomm (t : ℝ) : Commute W (S.flow f t) :=
    (h.commute hq t 1).symm.inv_left.mul_left (h.commute hh t 1).symm
  have hm := h.move g
  rw [S.cut_unbounded hg hc one_pos] at hm ⊢
  exact (S.path h.allowed).base_change hW hcomm hm

theorem CutData.ratio (D : CutData S) {K : ℝ} (hf : Continuous f) (hb : ∀ x, |f x| ≤ K)
    (hc : Continuous g) (hg : Subquadratic g) {r : ℝ} (hr : 0 < r) :
    (S.modular.boost (S.net.cut g) r)⁻¹ * S.modular.boost (S.net.cut (f+g)) r =
      S.flow f (r⁻¹-1) :=
  ((D.exact_bounded hf hb).path hg hc).ratio_right hr

end UniqueCFT.Geometry.Wedge
end
