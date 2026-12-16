module

public import UniqueCFT.Analysis.Modular.Bisognano.Decay
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Uniformly rapidly decreasing parameter families on a closed strip. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Filter Set
open scoped Topology ContDiff SchwartzMap

variable {m : ℕ} {F : ℂ → Flat m → ℂ} {S : Set ℂ}

structure RapidFamily (F : ℂ → Flat m → ℂ) (S : Set ℂ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry F)
  hol : ∀ n p, Differentiable ℂ (fun z => iteratedFDeriv ℝ n (F z) p)
  bound : ∀ D : Set ℂ, IsCompact D → D ⊆ S → ∀ k n : ℕ,
    ∃ C : ℝ, ∀ z ∈ D, ∀ p, ‖p‖^k * ‖iteratedFDeriv ℝ n (F z) p‖ ≤ C

/-- The weighted evaluation of the n-jet is a complex-linear map. -/
def weighted (k n : ℕ) (p : Flat m) : 𝓢(Flat m,ℂ) →ₗ[ℂ] Jet m n where
  toFun f := (‖p‖^k : ℝ) • iteratedFDeriv ℝ n f p
  map_add' f g := by
    change (‖p‖^k : ℝ) • iteratedFDeriv ℝ n ((f : Flat m → ℂ) + (g : Flat m → ℂ)) p = _
    rw [iteratedFDeriv_add_apply (f.smooth _).contDiffAt (g.smooth _).contDiffAt, smul_add]
  map_smul' c f := by
    change (‖p‖^k : ℝ) • iteratedFDeriv ℝ n (c • (f : Flat m → ℂ)) p = _
    rw [iteratedFDeriv_const_smul_apply (f.smooth _).contDiffAt, smul_comm]
    rfl

theorem norm_weighted (k n : ℕ) (p : Flat m) (f : 𝓢(Flat m, ℂ)) :
    ‖weighted k n p f‖ = ‖p‖^k * ‖iteratedFDeriv ℝ n f p‖ := by
  change ‖(‖p‖^k : ℝ) • iteratedFDeriv ℝ n f p‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

theorem smooth_fixed (h : ContDiff ℝ ∞ (Function.uncurry F)) (z : ℂ) :
    ContDiff ℝ ∞ (F z) :=
  h.comp (contDiff_const.prodMk contDiff_id)

private theorem smooth_partial (h : ContDiff ℝ ∞ (Function.uncurry F)) (i : Fin m) :
    ContDiff ℝ ∞ (Function.uncurry fun z => partialAt i (F z)) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry F)) := h.fderiv_right (by simp)
  have he : (Function.uncurry fun z => partialAt i (F z)) =
      fun q => fderiv ℝ (Function.uncurry F) q (0, Pi.single i 1) := by
    funext q
    have hx : HasFDerivAt (fun y : Flat m => (q.1,y))
        (ContinuousLinearMap.inr ℝ ℂ (Flat m)) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have he := ((h.differentiable (by simp) _).hasFDerivAt.comp q.2 hx).fderiv
    exact DFunLike.congr_fun he (Pi.single i 1)
  rw [he]
  exact hd.clm_apply contDiff_const

namespace RapidFamily

variable (h : RapidFamily F S)

def test (z : ℂ) : 𝓢(Flat m,ℂ) := by
  classical
  refine if hz : z ∈ S then ⟨F z, smooth_fixed h.smooth z, ?_⟩ else 0
  intro k n
  obtain ⟨C, hb⟩ := h.bound {z} isCompact_singleton (singleton_subset_iff.mpr hz) k n
  exact ⟨C, hb z (mem_singleton _)⟩

theorem test_apply {z : ℂ} (hz : z ∈ S) (p : Flat m) : h.test z p = F z p := by
  rw [test, dite_eq_left hz]
  rfl

theorem weighted_eq {z : ℂ} (hz : z ∈ S) (k n : ℕ) (p : Flat m) :
    weighted k n p (h.test z) = (‖p‖^k : ℝ) • iteratedFDeriv ℝ n (F z) p := by
  change (‖p‖^k : ℝ) • iteratedFDeriv ℝ n (⇑(h.test z)) p = _
  rw [show ⇑(h.test z) = F z by funext x; exact h.test_apply hz x]

include h in
theorem joint (n : ℕ) :
    Continuous (fun x : ℂ × Flat m => iteratedFDeriv ℝ n (F x.1) x.2) := by
  have hj : Continuous (fun x : ℂ × Flat m =>
      coordinates m n (iteratedFDeriv ℝ n (F x.1) x.2)) := by
    apply continuous_pi
    intro v
    have he := entry_closed (P := fun G => ContDiff ℝ ∞ (Function.uncurry G))
      (fun _ => smooth_fixed) (fun _ => smooth_partial) h.smooth v
    exact he.continuous
  obtain ⟨L,hL⟩ := coordinates_inverse m n
  simpa only [Function.comp_def, hL] using L.continuous.comp hj

end RapidFamily
end UniqueCFT.Modular.Bisognano
end
