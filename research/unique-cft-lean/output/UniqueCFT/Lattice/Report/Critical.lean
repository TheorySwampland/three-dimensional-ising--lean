module

public import UniqueCFT.Lattice.Report.Spin
public import UniqueCFT.Lattice.Report.Delete
public import UniqueCFT.Lattice.Mirror.Cylinder
public import UniqueCFT.Lattice.Mixing.Covariance
public import UniqueCFT.Lattice.ExternalField.Critical
import Mathlib.Tactic.Linarith

/-! A comparison at the genuine infinite-volume critical spin law.
Private report coins are averaged only after fixing all spins. Relative
mixing of spin cylinders then controls arbitrary exterior letter records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixing MeasureTheory Filter IsingI.BoxHit

variable {ν : CriticalState} {o : Site} {r R b : ℕ} {C : ℝ}

/-- Pass the uniform finite-domain odds estimate to arbitrary real
cylinder tests of the critical state. -/
theorem critical_covariance (h : ExteriorCrossRatio ν b C) (hC : 0 ≤ C)
    (hr : 0 < r) (hR : b * r ≤ R) {S T : Finset Site}
    (hs : ∀ x ∈ S, latticeRadius (x - o) ≤ r)
    (ht : ∀ x ∈ T, R ≤ latticeRadius (x - o))
    {F G : SpinConfiguration → ℝ} (hF : SpinLocal S F) (hG : SpinLocal T G) :
    |(∫ σ, F σ * G σ ∂ν.val.toMeasure) -
      (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, G σ ∂ν.val.toMeasure)| ≤
      C * Real.sqrt (density ν R / density ν r) *
        (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |G σ| ∂ν.val.toMeasure) := by
  apply integral_covariance_le_of_eventually ν hF hG
  apply Eventually.of_forall
  intro N
  have hb := h (box N) o r R hr hR (Mixing.inside (box N) o r) (outside (box N) o R)
    (fun _ hx => Mixing.mem_inside.mp hx) (fun _ hx => mem_outside.mp hx) 0
  have hc := le_add_of_nonneg_right (a := (1 : ℝ)) (mul_nonneg hC (Real.sqrt_nonneg (density ν R / density ν r)))
  simpa only [add_sub_cancel_left] using covariance_of_crossRatio hb hc
    (hF.restrict_inside hs N) (hG.restrict_outside ht N)

variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
  {J S : Finset I} {f : (I → A) → ℝ} {ε : ℝ}

/-- Disjointness refers to the report indices. The actual localization
hypotheses refer to their microscopic spin supports. -/
theorem Instrument.critical_comparison (K : I → Instrument A)
    (h : ExteriorCrossRatio ν b C) (hC : 0 ≤ C) (hr : 0 < r) (hR : b * r ≤ R)
    (hS : S ⊆ J) (hs : ∀ i ∈ S, ∀ x ∈ (K i).sites, latticeRadius (x - o) ≤ r)
    (ht : ∀ i ∈ Jᶜ, ∀ x ∈ (K i).sites, R ≤ latticeRadius (x - o))
    (hf : Reads S f) (hf' : ∀ x, |f x| ≤ 1) :
    ExteriorComparison ((array K).law ν.val) J f (C * Real.sqrt (density ν R / density ν r)) := by
  intro g hg hg'
  let F := fun σ => ((array K).kernel σ).mean f
  let G := fun σ => ((array K).kernel σ).mean g
  have hF := array_local K hf
  have hG := array_local K hg
  have hnear : ∀ x ∈ S.biUnion (fun i => (K i).sites), latticeRadius (x - o) ≤ r := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp hx
    exact hs i hi x hx'
  have hfar : ∀ x ∈ Jᶜ.biUnion (fun i => (K i).sites), R ≤ latticeRadius (x - o) := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp hx
    exact ht i hi x hx'
  have hc := critical_covariance h hC hr hR hnear hfar hF hG
  have hdisj : Disjoint S Jᶜ :=
    Finset.disjoint_left.mpr fun _ hi hj => Finset.mem_compl.mp hj (hS hi)
  have hprod (σ) : ((array K).kernel σ).mean (fun x => f x * g x) = F σ * G σ :=
    Law.array_disjoint hf hg hdisj (fun i => (K i).kernel σ)
  have hnorm : (∫ σ, |F σ| ∂ν.val.toMeasure) ≤ 1 := by
    have hle := integral_mono (hF.abs.integrable ν.val) (integrable_const (1 : ℝ))
      (fun σ => ((array K).kernel σ).abs_mean_bound hf')
    simpa using hle
  have hpos (σ) : 0 ≤ G σ := (((array K).kernel σ).mean_pos hg').le
  rw [law_mean, law_mean, law_mean]
  simp_rw [hprod]
  refine hc.trans ?_
  have hh : (∫ σ, |G σ| ∂ν.val.toMeasure) = ∫ σ, G σ ∂ν.val.toMeasure :=
    integral_congr_ae (Eventually.of_forall fun σ => abs_of_nonneg (hpos σ))
  change _ * (∫ σ, |G σ| ∂ν.val.toMeasure) ≤ _
  rw [hh]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg hC
    (Real.sqrt_nonneg _)) hnorm) (integral_nonneg hpos)

/-- Uniform over the alphabet sizes, the actual instruments, the finite
report region, and every specified coarse outcome, however unlikely. -/
theorem exists_critical_posterior_bound (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
        (K : I → Instrument A) (T : (I → A) → Law B) (y : B)
        (o : Site) (r R : ℕ) (J S : Finset I) (f : (I → A) → ℝ) (ε : ℝ),
        0 < r → b * r ≤ R → S ⊆ J →
        (∀ i ∈ S, ∀ x ∈ (K i).sites, latticeRadius (x - o) ≤ r) →
        (∀ i ∈ Jᶜ, ∀ x ∈ (K i).sites, R ≤ latticeRadius (x - o)) →
        Reads S f → (∀ x, |f x| ≤ 1) → LogOscillation J (fun x => (T x).mass y) ε →
        let p := (Instrument.array K).law ν.val
        |(p.posterior T y).mean f - p.mean f| ≤
          Real.exp ε - 1 + C * Real.sqrt (density ν R / density ν r) := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_exterior_crossRatio ν
  refine ⟨b, C, hb, hC, ?_⟩
  intro I A B _ _ _ _ K T y o r R J S f ε hr hR hS hs ht hf hf' hosc
  exact (Instrument.critical_comparison K h hC.le hr hR hS hs ht hf hf').posterior hf' T y hosc

end UniqueCFT.Report
end
