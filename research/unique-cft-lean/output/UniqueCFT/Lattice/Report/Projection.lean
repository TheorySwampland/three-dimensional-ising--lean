module

public import UniqueCFT.Lattice.Report.Microscopic
public import UniqueCFT.Lattice.Report.Screen
public import UniqueCFT.Lattice.Mixing.GermMoment
import Mathlib.Algebra.BigOperators.Field

/-! Projection of a letter rule onto any microscopic record. In particular
a newer instrument may use a larger spin support than the old one. The
joint law of successive outputs is computed from true spin integrals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D
open Entropy (Pattern readPattern cylinder measurableSet_cylinder)
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B] {s t : Finset Site}

theorem sum_pattern_integrals (ν : CriticalState) (s : Finset Site)
    {f : SpinConfiguration → ℝ} (hf : Integrable f ν.val.toMeasure) :
    ∑ x : Pattern s, ∫ σ in cylinder x, f σ ∂ν.val.toMeasure = ∫ σ, f σ ∂ν.val.toMeasure := by
  have hd : Pairwise (Function.onFun Disjoint (fun x : Pattern s => cylinder x)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (Eq.trans (Eq.symm hx) hy)
  have hu : (⋃ x : Pattern s, cylinder x) = Set.univ := Set.eq_univ_of_forall fun σ =>
    Set.mem_iUnion.mpr ⟨readPattern s σ, rfl⟩
  rw [← integral_iUnion_fintype (fun x : Pattern s => measurableSet_cylinder x) hd
    (fun _ => hf.integrableOn), hu, setIntegral_univ]

theorem micro_mean (ν : CriticalState) (s : Finset Site) (f : Pattern s → ℝ) :
    (microscopic ν s).mean f = ∫ σ, f (readPattern s σ) ∂ν.val.toMeasure := by
  have hl : Mixing.SpinLocal s (fun σ => f (readPattern s σ)) :=
    fun _ _ h => congrArg f (funext fun i => h i.val i.property)
  rw [← sum_pattern_integrals ν s (hl.integrable ν.val)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [setIntegral_congr_fun (measurableSet_cylinder x)
    (g := fun _ => f x) (fun _ hx => congrArg f hx), setIntegral_const]
  rfl

namespace Instrument

variable (ν : CriticalState) (P : Instrument A) (Q : Instrument B)

/-- Realize a finite-spin rule on the original infinite state. -/
def onPattern (T : Pattern s → Law A) : Instrument A where
  sites := s
  kernel σ := T (readPattern s σ)
  locality a _ _ he :=
    congrArg (fun x => (T x).mass a) (funext fun i => he i.val i.property)

theorem law_onPattern (T : Pattern s → Law A) :
    (onPattern T).law ν.val = (microscopic ν s).bind T := by
  ext a
  exact (micro_mean ν s (fun x => (T x).mass a)).symm

/-- Pair two instruments using independent random numbers given the spins. -/
def together : Instrument (A × B) where
  sites := P.sites ∪ Q.sites
  kernel σ := (P.kernel σ).pair (Q.kernel σ)
  locality a := ((P.locality a.1).mono Finset.subset_union_left).mul
    ((Q.locality a.2).mono Finset.subset_union_right)

/-- Conditional output law given an arbitrary spin pattern. -/
def given (s : Finset Site) (x : Pattern s) : Law A where
  mass a := (∫ σ in cylinder x, (P.kernel σ).mass a ∂ν.val.toMeasure) /
    (microscopic ν s).mass x
  positive a := by
    obtain ⟨m, hm, hfloor⟩ := P.floor a
    have hle := setIntegral_mono (s := cylinder x)
      (integrable_const m) ((P.locality a).integrable ν.val).integrableOn hfloor
    rw [setIntegral_const, smul_eq_mul] at hle
    exact div_pos ((mul_pos (pattern_positive ν x) hm).trans_le hle) (pattern_positive ν x)
  total := by
    rw [← Finset.sum_div, ← integral_finsetSum Finset.univ
      (fun a _ => ((P.locality a).integrable ν.val).integrableOn)]
    simp only [Law.total, setIntegral_const, smul_eq_mul, mul_one]
    exact div_self (pattern_positive ν x).ne'

theorem given_mass (x : Pattern s) (a : A) :
    (microscopic ν s).mass x * (P.given ν s x).mass a =
      ∫ σ in cylinder x, (P.kernel σ).mass a ∂ν.val.toMeasure :=
  mul_div_cancel₀ _ (pattern_positive ν x).ne'

theorem bind_given (s : Finset Site) :
    (microscopic ν s).bind (P.given ν s) = P.law ν.val := by
  ext a
  rw [Law.bind_mass, Law.mean]
  simp_rw [P.given_mass ν]
  exact sum_pattern_integrals ν s ((P.locality a).integrable ν.val)

theorem joint_given (T : Pattern s → Law A) :
    (microscopic ν s).joint T (Q.given ν s) = ((onPattern T).together Q).law ν.val := by
  ext z
  let F := (onPattern T).together Q
  change _ = ∫ σ, (F.kernel σ).mass z ∂ν.val.toMeasure
  rw [← sum_pattern_integrals ν s ((F.locality z).integrable ν.val)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (microscopic ν s).mass x * ((T x).mass z.1 * (Q.given ν s x).mass z.2) = _
  rw [mul_left_comm, Q.given_mass ν, ← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_cylinder x)
  intro σ hσ
  change _ = (T (readPattern s σ)).mass z.1 * (Q.kernel σ).mass z.2
  rw [show readPattern s σ = x from hσ]

/-- The true joint density of two finite observations, requiring no
common ambient hidden sample space across scales. -/
def observedDensity (ν : CriticalState) (P : Instrument A) (Q : Instrument B) (z : A × B) : ℝ :=
  ((P.together Q).law ν.val).mass z / ((P.law ν.val).mass z.1 * (Q.law ν.val).mass z.2)

theorem observed_weighted :
    weighted (P.law ν.val) (Q.law ν.val) (observedDensity ν P Q) =
      fun a b => ((P.together Q).law ν.val).mass (a, b) := by
  funext a b
  exact mul_div_cancel₀ _ (mul_pos (Law.positive _ _) (Law.positive _ _)).ne'

end Instrument
end UniqueCFT.Report
end
