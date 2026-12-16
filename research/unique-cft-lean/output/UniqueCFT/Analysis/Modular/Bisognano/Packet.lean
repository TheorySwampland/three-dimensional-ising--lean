module

public import UniqueCFT.Analysis.Modular.Bisognano.Transform
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Ring

/-!
# Closed class of frequency kernels

An amplitude may be differentiated or multiplied by coordinates
without enlarging its compact support. The same assertion for the
frequency cutoff keeps all later estimates on one common region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory Filter
open scoped ContDiff Topology

variable {m : ℕ} {K S : Set (Flat m)} {P : Phase m}
    {a : Flat m → ℝ} {g : Flat m → ℂ} {F G : ℂ → Flat m → ℂ}

structure Cutoff (S : Set (Flat m)) (a : Flat m → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  support : tsupport a ⊆ S
  bound : ∀ k : ℕ, ∃ C : ℝ, ∀ p, ‖iteratedFDeriv ℝ k a p‖ ≤ C

theorem Cutoff.derivative (ha : Cutoff S a) (i : Fin m) :
    Cutoff S (fun p => fderiv ℝ a p (Pi.single i 1)) where
  smooth := (ha.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  support := (tsupport_fderiv_apply_subset ℝ _).trans ha.support
  bound := partial_bound ha.smooth ha.bound i

/-- Closure under sums and entire coefficients permits repeated use of
the differentiation and integration by parts identities. -/
inductive Packet (P : Phase m) (K S : Set (Flat m)) : (ℂ → Flat m → ℂ) → Prop
  | zero : Packet P K S (fun _ _ => 0)
  | atom : ∀ {a g}, Cutoff S a → Amplitude K g →
      Packet P K S (fun z p => (a p : ℂ) * P.transform K g z p)
  | add : ∀ {F G}, Packet P K S F → Packet P K S G →
      Packet P K S (fun z p => F z p + G z p)
  | mul : ∀ {B : ℂ → ℂ} {F}, Differentiable ℂ B → Packet P K S F →
      Packet P K S (fun z p => B z * F z p)

namespace Packet

theorem sum {ι : Type*} [Fintype ι] {H : ι → ℂ → Flat m → ℂ}
    (h : ∀ i, Packet P K S (H i)) : Packet P K S (fun z p => ∑ i, H i z p) := by
  classical
  suffices ∀ s : Finset ι, Packet P K S (fun z p => ∑ i ∈ s, H i z p) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (P := P) (K := K) (S := S))
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem smooth (h : Packet P K S F) : ContDiff ℝ ∞ F.uncurry := by
  induction h with
  | zero => exact contDiff_const
  | atom ha hg =>
    exact (Complex.ofRealCLM.contDiff.comp (ha.smooth.comp contDiff_snd)).mul
      (P.transform_smooth hg)
  | add _ _ hf hg => exact hf.add hg
  | mul hb _ hf =>
    have hc : ContDiff ℝ ∞ _ := (hb.contDiff (n := ∞)).restrict_scalars ℝ
    exact (hc.comp contDiff_fst).mul hf

theorem slice (h : Packet P K S F) (z : ℂ) : ContDiff ℝ ∞ (F z) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem entire (h : Packet P K S F) (p : Flat m) : Differentiable ℂ (fun z => F z p) := by
  induction h with
  | zero => exact differentiable_const _
  | atom _ hg => exact (P.transform_entire hg p).const_mul _
  | add _ _ hf hg => exact hf.add hg
  | mul hb _ hf => exact hb.mul hf

theorem coordinate (h : Packet P K S F) (i : Fin m) :
    Packet P K S (fun z p => (p i : ℂ) * F z p) := by
  induction h with
  | zero => simpa only [mul_zero] using (zero (P := P) (K := K) (S := S))
  | @atom a g ha hg =>
    obtain ⟨B,hB,hb⟩ := P.inverse i
    have he : (fun z p => (p i : ℂ) * ((a p : ℂ) * P.transform K g z p)) =
        fun z p => ∑ j, -B j z * ((a p : ℂ) * P.transform K (partialAt j g) z p) := by
      funext z p
      rw [hb, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_neg (P.transform K (partialAt j g) z p), ← P.transform_parts hg]
      ring
    rw [he]
    exact sum (H := fun j z p => -B j z * ((a p : ℂ) * P.transform K (partialAt j g) z p))
      fun j => mul (hB j).neg (atom ha (hg.partialDeriv j))
  | add _ _ hf hg =>
    simp only [mul_add]
    exact hf.add hg
  | @mul B F hb _ hf =>
    have he (z : ℂ) (p : Flat m) : (p i : ℂ) * (B z * F z p) = B z * (p i * F z p) :=
      mul_left_comm _ _ _
    simp only [he]
    exact mul hb hf

private theorem derivative_atom (ha : Cutoff S a) (hg : Amplitude K g) (i : Fin m) :
    Packet P K S (fun z => partialAt i (fun p => (a p : ℂ) * P.transform K g z p)) := by
  let H (j : Fin m) (z : ℂ) (p : Flat m) :=
    P.angle z (Pi.single i 1) (Pi.single j 1) *
      ((a p : ℂ) * P.transform K (fun x => (x j : ℂ) * g x) z p)
  have he : (fun z => partialAt i (fun p => (a p : ℂ) * P.transform K g z p)) =
      fun z p => ((fderiv ℝ a p (Pi.single i 1) : ℝ) : ℂ) * P.transform K g z p +
        ∑ j, H j z p := by
    funext z p
    have hf : Differentiable ℝ (P.transform K g z) :=
      ((P.transform_smooth hg).comp
        (show ContDiff ℝ ∞ (fun p : Flat m => (z,p)) by fun_prop)).differentiable (by simp)
    have ha' := Complex.ofRealCLM.hasFDerivAt.comp p
      (ha.smooth.differentiable (by simp) p).hasFDerivAt
    have hd := (ha'.mul (hf p).hasFDerivAt).fderiv
    change fderiv ℝ ((Complex.ofRealCLM ∘ a) * P.transform K g z) p (Pi.single i 1) = _
    rw [hd, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hp := P.transform_partial hg z p i
    unfold partialAt at hp
    rw [hp, Finset.mul_sum]
    simp only [H, Function.comp_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rw [mul_comm (P.transform K g z p), add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  exact (atom (ha.derivative i) hg).add (sum (H := H)
    fun j => mul (P.entire _ _) (atom ha (hg.position j)))

theorem derivative (h : Packet P K S F) (i : Fin m) :
    Packet P K S (fun z => partialAt i (F z)) := by
  induction h with
  | zero =>
    have he : partialAt i (fun _ => 0 : Flat m → ℂ) = (fun _ => 0) := by
      funext p
      simp [partialAt]
    simp only [he]
    exact zero
  | atom ha hg => exact derivative_atom ha hg i
  | @add F G h₁ h₂ hf hg =>
    have he (z : ℂ) : partialAt i (fun p => F z p + G z p) =
        fun p => partialAt i (F z) p + partialAt i (G z) p := by
      funext p
      simp only [partialAt, fderiv_fun_add ((h₁.slice z).differentiable (by simp) p)
        ((h₂.slice z).differentiable (by simp) p), add_apply]
    simp_rw [he]
    exact hf.add hg
  | @mul B F hb h₁ hf =>
    have he (z : ℂ) : partialAt i (fun p => B z * F z p) =
        fun p => B z * partialAt i (F z) p := by
      funext p
      simp only [partialAt, fderiv_const_mul ((h₁.slice z).differentiable (by simp) p) (B z),
        smul_apply, smul_eq_mul]
    simp_rw [he]
    exact mul hb hf

end Packet

end UniqueCFT.Modular.Bisognano
end
