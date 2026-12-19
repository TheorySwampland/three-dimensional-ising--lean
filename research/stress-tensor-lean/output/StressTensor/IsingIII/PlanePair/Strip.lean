module

public import StressTensor.IsingIII.PlanePair.Pair
import Mathlib.Data.List.Induction

/-! # Fixed even words in a short time strip -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.PlanePair

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Planar

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem timeCut_vacuum (t : ℝ) (u : Plane.trials) (n : ℕ) :
    timeCut M hμ t u n (GNS.vacuum R) =
      (Edge.clock R).U t (cut M hμ u n (GNS.vacuum R)) := by
  have ht : (Edge.clock R).U (-t) (GNS.vacuum R) = GNS.vacuum R :=
    GNS.timeGroup_vacuum R Diamond.time _
  simp only [timeCut, mul_apply_eq_comp, ht]

/-- One nonzero real cutoff on the vacuum works at every pair of
times in a sufficiently short open strip. -/
theorem nonzero_strip (u : Plane.trials) (n : ℕ)
    (hu : cut M hμ u n (GNS.vacuum R) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, |t| < δ → |s| < δ →
      ⟪GNS.vacuum R, (timeCut M hμ t u n * timeCut M hμ s u n) (GNS.vacuum R)⟫_ℂ ≠ 0 := by
  let V (t : ℝ) := timeCut M hμ t u n (GNS.vacuum R)
  have hc : Continuous V := by
    simp only [V,timeCut_vacuum]
    exact (Edge.clock R).continuous _
  have h₀ : V 0 ≠ 0 := by
    unfold V
    rw [timeCut_vacuum, (Edge.clock R).zero, one_apply_eq_self]
    exact hu
  have hi : Continuous (fun p : ℝ × ℝ => ⟪V p.1, V p.2⟫_ℂ) :=
    (hc.comp continuous_fst).inner (hc.comp continuous_snd)
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    ((hi.tendsto (0,0)).eventually_ne (inner_self_ne_zero.mpr h₀))
  refine ⟨δ,hδ,fun t s ht hs => ?_⟩
  rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, (timeCut_selfAdjoint M hμ t u n).star_eq]
  apply hd (y := (t,s))
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
  exact ⟨ht,hs⟩

variable {P : GNS.space R →L[ℂ] GNS.space R}

/-- Even words in a common small strip fix the vacuum sector. If all
single cutoffs annihilate the vacuum, every nonempty word vanishes. -/
theorem CommutesSeparated.even_words (hc : CommutesSeparated M hμ P)
    (hv : P (GNS.vacuum R) = GNS.vacuum R) (ht : ∀ t, Commute P ((Edge.clock R).U t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : List (GNS.space R →L[ℂ] GNS.space R),
      (∀ A ∈ w, A ∈ letters M hμ δ) → Even w.length →
      P (w.prod (GNS.vacuum R)) = w.prod (GNS.vacuum R) := by
  by_cases he : ∃ u n, cut M hμ u n (GNS.vacuum R) ≠ 0
  · obtain ⟨v,m,hn⟩ := he
    obtain ⟨δ,hδ,hn⟩ := nonzero_strip M hμ v m hn
    refine ⟨δ,hδ,?_⟩
    intro w hw hlen
    induction w using List.twoStepInduction with
    | nil => exact hv
    | singleton => simp at hlen
    | cons_cons A B w ih _ =>
      obtain ⟨t,u,j,hu,rfl⟩ := hw A List.mem_cons_self
      obtain ⟨s,q,k,hq,rfl⟩ := hw B (List.mem_cons_of_mem _ List.mem_cons_self)
      have hw' : ∀ X ∈ w, X ∈ letters M hμ δ := fun X hX =>
        hw X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hX))
      have he' : Even w.length := by
        obtain ⟨l,hl⟩ := hlen
        simp only [List.length_cons] at hl
        exact ⟨l-1,by omega⟩
      exact hc.adjoin_pair M hμ ht t s v m (hn t s hu hq) u q j k w hw' (ih hw' he')
  push Not at he
  have hz (w : List (GNS.space R →L[ℂ] GNS.space R))
      (hw : ∀ A ∈ w, A ∈ letters M hμ 1) :
      w.prod (GNS.vacuum R) = 0 ∨ w.prod (GNS.vacuum R) = GNS.vacuum R := by
    induction w with
    | nil => exact .inr rfl
    | cons A w ih =>
      left
      rw [List.prod_cons, mul_apply_eq_comp]
      rcases ih (fun X hX => hw X (List.mem_cons_of_mem _ hX)) with h|h
      · rw [h, map_zero]
      obtain ⟨t,u,n,_,rfl⟩ := hw A List.mem_cons_self
      rw [h, timeCut_vacuum, he u n, map_zero]
  refine ⟨1,one_pos,fun w hw _ => ?_⟩
  rcases hz w hw with h|h
  · rw [h, map_zero]
  rw [h,hv]

end StressTensor.IsingIII.PlanePair
