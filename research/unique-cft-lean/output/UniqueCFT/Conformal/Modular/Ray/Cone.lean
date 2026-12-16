module

public import UniqueCFT.Conformal.Modular.Ray.Local
public import UniqueCFT.Conformal.Modular.Inclusion.Positive
public import UniqueCFT.Geometry.Wedge.Exhaustion
import Mathlib.Tactic.Linarith

/-!
# A single scaled translation fills the truncated cone

A half-height translation has a cyclic overlap. Its translates are
contained in the ambient truncated cone, whose commutant is cyclic.
Once half-height invariance holds, modular covariance gives every
positive height.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Reverse

open Geometry.Wedge Geometry.RayCut UniqueCFT.Modular.Inclusion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {U : Flow (Motion E)}

theorem scale_inclusion (h : StandardAt M Ω)
    (hs : ∀ s t : ℝ, unitary (standard h.1 h.2) s * U t =
      U (Real.exp s*t) * unitary (standard h.1 h.2) s)
    {c : ℝ} (hc : 0 < c) (hi : conjugate (U c) M ≤ M)
    (t : ℝ) (ht : 0 ≤ t) : conjugate (U t) M ≤ M := by
  rcases ht.eq_or_lt with rfl | hp
  · rw [U.zero, conjugate_one]
  let s := Real.log (t/c)
  have he := hs s c
  rw [show Real.exp s = t/c from Real.exp_log (div_pos hp hc), div_mul_cancel₀ _ hc.ne'] at he
  have hh := conjugate_mono (unitary (standard h.1 h.2) s) hi
  rwa [← conjugate_mul, he, conjugate_mul, automorphism h.1 h.2] at hh

variable {G : Ground E} (K : Kinematics G) {a b : ℝ}

theorem standard_tube (G : Ground E) (ha : 0 < a) (hb : 0 < b) :
    StandardAt (G.net.alg (tube a a b)) G.vacuum :=
  ⟨G.cyclic _ (isOpen_tube _ _ _) (tube_nonempty ha hb),
    cyclic_anti (G.net.mono (tube_subset_region ha b))
      (G.standardCut (Allowed.parabolic (inv_pos.mpr ha) 0 0)).2⟩

def ScalesTube (K : Kinematics G) (ha : 0 < a) (hb : 0 < b) : Prop :=
  let h := standard_tube G ha hb
  ∀ s t : ℝ, unitary (standard h.1 h.2) s * K.weyl.vertical t =
      K.weyl.vertical (Real.exp s*t) * unitary (standard h.1 h.2) s

theorem stable_tube (ha : 0 < a) (hb : 0 < b) (hs : ScalesTube K ha hb)
    (t : ℝ) (ht : 0 ≤ t) :
    conjugate (K.weyl.vertical t) (G.net.alg (tube a a b)) ≤ G.net.alg (tube a a b) := by
  have h := standard_tube G ha hb
  have hk := G.standardCut (Allowed.parabolic (inv_pos.mpr ha) 0 0)
  have hm := G.net.mono (tube_subset_region ha b)
  have hc := G.cyclic _ (isOpen_tube _ _ _) (tube_nonempty ha (half_pos hb))
  have hi : conjugate (K.weyl.vertical (b/2)) (G.net.alg (tube a a (b/2))) ≤
      G.net.alg (tube a a b) := by
    rw [K.vertical_image _ _ (isOpen_tube _ _ _)]
    exact G.net.mono (half_translate a b hb.le)
  have ho : conjugate (K.weyl.vertical (b/2)) (G.net.alg (tube a a b)) ≤
      G.net.cut (quad a⁻¹) := by
    rw [K.vertical_image _ _ (isOpen_tube _ _ _)]
    exact G.net.mono (vertical_subset_region ha b (half_pos hb).le)
  have hsub := G.net.mono (tube_mono (r := a) (a := a) le_rfl (half_le_self hb.le))
  have hu := algebra_inclusion h (U := K.weyl.vertical) K.verticalAxis_real hs
    (half_pos hb).le (K.vacuum_vertical _) hsub hc hi hk.2 hm ho
  exact scale_inclusion h hs (half_pos hb) hu t ht

/-- No upper bound or duality assumption on a modified fourth
geometric corner is used here. -/
theorem tube_eq_cone (ha : 0 < a) (hb : 0 < b) (hs : ScalesTube K ha hb) :
    G.net.alg (tube a a b) = G.net.cut (quad a⁻¹) := by
  apply le_antisymm (G.net.mono (tube_subset_region ha b))
  apply G.net.generate _ _ (isOpen_region _)
  intro p hp
  obtain ⟨z,hz,hp⟩ := vertical_cover ha hb hp
  refine ⟨_, tube_translate_open _ _ _, hp, ?_⟩
  rw [← K.vertical_image _ _ (isOpen_tube _ _ _)]
  exact stable_tube K ha hb hs z hz

end UniqueCFT.Modular.Reverse
end
