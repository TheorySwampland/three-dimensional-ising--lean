module

public import UniqueCFT.Analysis.Modular.Bisognano.Decay
public import UniqueCFT.Analysis.Modular.Bisognano.Integral
public import UniqueCFT.Analysis.Modular.Bisognano.Phase
import Mathlib.Tactic.Ring

/-!
# A compactly supported test transformed at complex boost time

Differentiation in momentum inserts coordinate factors into the test.
Conversely multiplication by momentum is transferred to the compactly
supported amplitude by integration by parts.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory Filter
open scoped ContDiff Topology

variable {m : ℕ} {K : Set (Flat m)} {g : Flat m → ℂ}

structure Amplitude (K : Set (Flat m)) (g : Flat m → ℂ) : Prop where
  compact : IsCompact K
  smooth : ContDiff ℝ ∞ g
  support : tsupport g ⊆ K

namespace Amplitude

theorem hasCompactSupport (h : Amplitude K g) : HasCompactSupport g :=
  h.compact.of_isClosed_subset (isClosed_tsupport g) h.support

theorem partialDeriv (h : Amplitude K g) (i : Fin m) : Amplitude K (partialAt i g) where
  compact := h.compact
  smooth := (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  support := (tsupport_fderiv_apply_subset ℝ _).trans h.support

theorem position (h : Amplitude K g) (i : Fin m) :
    Amplitude K (fun x => (x i : ℂ) * g x) where
  compact := h.compact
  smooth := (Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun x : Flat m => x i) by fun_prop)).mul h.smooth
  support := (tsupport_mul_subset_right (f := fun x : Flat m => (x i : ℂ))).trans h.support

end Amplitude

namespace Phase

variable (P : Phase m)

def transform (K : Set (Flat m)) (g : Flat m → ℂ) (z : ℂ) (p : Flat m) : ℂ :=
  ∫ x in K, P.plane z p x * g x

theorem transform_smooth (h : Amplitude K g) :
    ContDiff ℝ ∞ (P.transform K g).uncurry := by
  apply compact_smooth (F := fun q : ℂ × Flat m => fun x => P.plane q.1 q.2 x * g x) h.compact
  exact (P.plane_smooth.comp (by fun_prop :
    ContDiff ℝ ∞ (fun q : (ℂ × Flat m) × Flat m => (q.1.1,q.1.2,q.2)))).mul
      (h.smooth.comp contDiff_snd)

theorem transform_entire (h : Amplitude K g) (p : Flat m) :
    Differentiable ℂ (fun z => P.transform K g z p) := by
  refine compact_entire (F := fun z x => P.plane z p x * g x) h.compact ?_
    (fun x => (P.plane_entire p x).mul_const _)
  exact (P.plane_smooth.comp (by fun_prop :
    ContDiff ℝ ∞ (fun q : ℂ × Flat m => (q.1,p,q.2)))).mul (h.smooth.comp contDiff_snd)

theorem transform_full (h : Amplitude K g) (z : ℂ) (p : Flat m) :
    P.transform K g z p = ∫ x, P.plane z p x * g x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_notMem_tsupport (mt (@h.support x) hx), mul_zero]

theorem transform_partial (h : Amplitude K g) (z : ℂ) (p : Flat m) (i : Fin m) :
    partialAt i (P.transform K g z) p =
      ∑ j, P.angle z (Pi.single i 1) (Pi.single j 1) *
        P.transform K (fun x => (x j : ℂ) * g x) z p := by
  have hd : ContDiff ℝ ∞ (fun q : Flat m × Flat m => P.plane z q.1 q.2 * g q.2) :=
    (P.plane_smooth.comp (by fun_prop :
      ContDiff ℝ ∞ (fun q : Flat m × Flat m => (z,q.1,q.2)))).mul (h.smooth.comp contDiff_snd)
  unfold partialAt transform
  rw [compact_derivative (F := fun u x => P.plane z u x * g x) h.compact hd]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards with x
    rw [fderiv_mul_const ((P.plane_momentum z x).differentiable (by simp) p),
      smul_apply, smul_eq_mul, plane_dp, P.angle_expand z (Pi.single i 1) x,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro j _
    apply ContinuousOn.integrableOn_compact h.compact
    have h₁ := (P.plane_position z p).continuous
    have h₂ := h.smooth.continuous
    fun_prop

theorem transform_parts (h : Amplitude K g) (z : ℂ) (p : Flat m) (j : Fin m) :
    P.angle z p (Pi.single j 1) * P.transform K g z p =
      -P.transform K (partialAt j g) z p := by
  have h₁ := P.plane_position z p
  have hp := h.partialDeriv j
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := P.plane z p) (g := g) (v := Pi.single j 1)
    (((h₁.continuous_fderiv (by simp)).clm_apply continuous_const).mul h.smooth.continuous
      |>.integrable_of_hasCompactSupport h.hasCompactSupport.mul_left)
    ((h₁.continuous.mul hp.smooth.continuous).integrable_of_hasCompactSupport
      hp.hasCompactSupport.mul_left)
    ((h₁.continuous.mul h.smooth.continuous).integrable_of_hasCompactSupport
      h.hasCompactSupport.mul_left)
    (fun x _ => h₁.differentiable (by simp) x) (fun x _ => h.smooth.differentiable (by simp) x)
  rw [P.transform_full h, P.transform_full hp, ← integral_const_mul]
  refine Eq.trans ?_ (neg_eq_iff_eq_neg.mp hi.symm)
  apply integral_congr_ae
  filter_upwards with x
  rw [P.plane_dx]
  ring

end Phase

end UniqueCFT.Modular.Bisognano
end
