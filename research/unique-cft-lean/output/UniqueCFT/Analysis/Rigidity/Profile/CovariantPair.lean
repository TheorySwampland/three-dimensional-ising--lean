module

public import UniqueCFT.Analysis.Rigidity.Profile.Covariant
public import UniqueCFT.Analysis.Rigidity.Profile.Coupling

/-! Transfer of output symmetries for a two-input kernel with
individually invariant inputs. No regularity of the lower corner
selection under permutations or reflections is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open ContinuousLinearMap

variable {V W Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [Fintype ι] [DecidableEq ι]
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {b : ℕ} {f : Grid ι → Bilinear V W Z}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

theorem Scheme.covariant_pair (h : Scheme b (radial ι) (coupling A E F) f)
    (ρ : Grid ι → Grid ι) (R : Point ι → Point ι) (T : Z →L[ℝ] Z)
    (hρ : ∀ (m : ℕ) z, ρ (m • z) = m • ρ z)
    (hs : ∀ n z, R (site b n z) = site b n (ρ z))
    (hR : Continuous R) (h₀ : ∀ x, x ≠ 0 → R x ≠ 0)
    (hF : ∀ z, T (F z) = F (T z))
    (hf : ∀ z v w, f (ρ z) v w = T (f z v w)) {x : Point ι} (hx : x ≠ 0)
    (v : V) (w : W) :
    kernel b (coupling A E F) f (R x) v w = T (kernel b (coupling A E F) f x v w) := by
  let S : Bilinear V W Z →L[ℝ] Bilinear V W Z :=
    compL ℝ V (W →L[ℝ] Z) (W →L[ℝ] Z) (compL ℝ W Z Z T)
  have ht (g : Bilinear V W Z) (x : V) (y : W) : S g x y = T (g x y) := rfl
  have hc (g : Bilinear V W Z) : coupling A E F (S g) = S (coupling A E F g) := by
    ext x y
    rw [coupling_apply,ht,ht,coupling_apply]
    apply F.injective
    rw [F.apply_symm_apply,← hF,F.apply_symm_apply]
  have hd (z : Grid ι) : f (ρ z) = S (f z) := by
    ext x y
    exact hf z x y
  rw [h.covariant ρ R S hρ hs hR h₀ S.continuous hc hd hx,ht]

end UniqueCFT.Rigidity.Profile
end
