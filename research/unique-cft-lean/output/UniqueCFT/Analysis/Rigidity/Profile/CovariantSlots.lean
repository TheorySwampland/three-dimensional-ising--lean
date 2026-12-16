module

public import UniqueCFT.Analysis.Rigidity.Profile.CovariantError
public import UniqueCFT.Analysis.Rigidity.Profile.Slot

/-! Test the intertwining defect of a bilinear lattice table one
coordinate at a time. The finite-dimensional bound on the entire
table then passes through the rescaling limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open ContinuousLinearMap

variable {V W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι]
    {C : V ≃L[ℝ] V} {F : W ≃L[ℝ] W} {b : ℕ} {f : Grid ι → Bilinear V V W}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem Scheme.covariant_slots (h : Scheme b (radial ι) (coupling C C F) f)
    (ρ : Grid ι → Grid ι) (R : Point ι → Point ι) (T : V →L[ℝ] V) (P : W →L[ℝ] W)
    (hρ : ∀ (m : ℕ) z, ρ (m • z) = m • ρ z)
    (hs : ∀ n z, R (site b n z) = site b n (ρ z))
    (hR : Continuous R) (h₀ : ∀ x, x ≠ 0 → R x ≠ 0)
    (hT : ∀ z, T (C z) = C (T z)) (hP : ∀ z, P (F z) = F (P z))
    (hf : ∀ v w (l : W →ₗ[ℝ] ℝ), ∃ Q, ∀ p, Control (radial ι) Q p
      (fun z => l (P (f (ρ z) v w) - f z (T v) (T w))))
    {x : Point ι} (hx : x ≠ 0) (v w : V) :
    P (kernel b (coupling C C F) f (R x) v w) =
      kernel b (coupling C C F) f x (T v) (T w) := by
  have := FiniteDimensional.completeSpace ℝ W
  let S : Bilinear V V W →L[ℝ] Bilinear V V W :=
    compL ℝ V (V →L[ℝ] W) (V →L[ℝ] W) (compL ℝ V W W P)
  let U : Bilinear V V W →L[ℝ] Bilinear V V W :=
    (compL ℝ V (V →L[ℝ] W) (V →L[ℝ] W) ((compL ℝ V V W).flip T)).comp
      ((compL ℝ V V (V →L[ℝ] W)).flip T)
  have hS (g : Bilinear V V W) (x y : V) : S g x y = P (g x y) := rfl
  have hU (g : Bilinear V V W) (x y : V) : U g x y = g (T x) (T y) := rfl
  have ha (g : Bilinear V V W) : coupling C C F (S g) = S (coupling C C F g) := by
    ext x y
    rw [coupling_apply,hS,hS,coupling_apply]
    apply F.injective
    rw [F.apply_symm_apply,← hP,F.apply_symm_apply]
  have hb (g : Bilinear V V W) : coupling C C F (U g) = U (coupling C C F g) := by
    ext x y
    rw [coupling_apply,hU,hU,coupling_apply,hT,hT]
  have he : ∃ Q, ∀ p, Control (V := Bilinear V V W) (radial ι) Q p
      (fun z => S (f (ρ z)) - U (f z)) :=
    Tested.slot (p := id)
      (g := fun _ : ℕ => fun z => S (f (ρ z)) - U (f z)) hf
  exact congrArg (fun g : Bilinear V V W => g v w)
    (h.covariant_mod ρ R S U hρ hs hR h₀ ha hb he hx)

end UniqueCFT.Rigidity.Profile
end
