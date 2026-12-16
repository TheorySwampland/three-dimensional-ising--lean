module

public import UniqueCFT.Lattice.Report.Local
public import UniqueCFT.Lattice.Mirror.Limit

/-! A finite alphabet sampled from the actual infinite spin law.
An instrument has a fixed finite spin support. The same construction
covers initial magnetic readings and every later finite block report. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixing MeasureTheory

/-- Report probabilities given the microscopic spins. -/
structure Instrument (A : Type*) [Fintype A] where
  sites : Finset Site
  kernel : SpinConfiguration → Law A
  locality : ∀ a, SpinLocal sites (fun σ => (kernel σ).mass a)

namespace Instrument

variable {A B I : Type*} [Fintype A] [Fintype B] (K : Instrument A)

theorem kernel_eq {σ τ : SpinConfiguration} (hs : ∀ v ∈ K.sites, σ v = τ v) :
    K.kernel σ = K.kernel τ := by
  ext a
  exact K.locality a σ τ hs

theorem mean_local (f : A → ℝ) :
    SpinLocal K.sites (fun σ => (K.kernel σ).mean f) :=
  fun _ _ h => congrArg (fun p : Law A => p.mean f) (K.kernel_eq h)

/-- Integrating over the actual spin configuration gives the unconditional
letter law. Every finite output still has strictly positive probability. -/
def law (ν : ProbabilityMeasure SpinConfiguration) : Law A where
  mass a := ∫ σ, (K.kernel σ).mass a ∂ν.toMeasure
  positive a := by
    have hs : Function.support (fun σ => (K.kernel σ).mass a) = Set.univ :=
      Set.eq_univ_of_forall fun σ => ((K.kernel σ).positive a).ne'
    rw [integral_pos_iff_support_of_nonneg (fun σ => ((K.kernel σ).positive a).le)
      ((K.locality a).integrable ν), hs, measure_univ]
    exact zero_lt_one
  total := by
    rw [← integral_finsetSum Finset.univ (fun a _ => (K.locality a).integrable ν)]
    simp [Law.total]

theorem law_mean (ν : ProbabilityMeasure SpinConfiguration) (f : A → ℝ) :
    (K.law ν).mean f = ∫ σ, (K.kernel σ).mean f ∂ν.toMeasure := by
  simp only [Law.mean, law, ← integral_mul_const]
  exact (integral_finsetSum Finset.univ
    (fun a _ => ((K.locality a).integrable ν).mul_const (f a))).symm

/-- A stochastic report made using the preceding finite alphabet. -/
def follow (T : A → Law B) : Instrument B where
  sites := K.sites
  kernel σ := (K.kernel σ).bind T
  locality b := K.mean_local (fun a => (T a).mass b)

theorem law_follow (T : A → Law B) (ν : ProbabilityMeasure SpinConfiguration) :
    (K.follow T).law ν = (K.law ν).bind T := by
  ext b
  exact (K.law_mean ν (fun a => (T a).mass b)).symm

variable [Fintype I] [DecidableEq I]

/-- Independent randomizations at different locations, conditional
on the common spin configuration. Supports need not be disjoint. -/
def array (K : I → Instrument A) : Instrument (I → A) where
  sites := Finset.univ.biUnion fun i => (K i).sites
  kernel σ := Law.array (fun i => (K i).kernel σ)
  locality a := by
    intro σ τ h
    have hk : (fun i => (K i).kernel σ) = (fun i => (K i).kernel τ) :=
      funext fun i => (K i).kernel_eq fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)
    exact congrArg (fun p => (Law.array p).mass a) hk

/-- Only the supports actually read by a statistic contribute. -/
theorem array_local (K : I → Instrument A) {S : Finset I} {f : (I → A) → ℝ}
    (hf : Reads S f) : SpinLocal (S.biUnion fun i => (K i).sites)
      (fun σ => ((array K).kernel σ).mean f) := by
  intro σ τ h
  exact Law.array_local hf fun i hi =>
    (K i).kernel_eq fun x hx => h x (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)

/-- A coarse record made independently in distinct blocks has exactly
the law obtained by first making the full fine record and then updating. -/
theorem law_array_follow (K : I → Instrument A) (T : I → A → Law B)
    (ν : ProbabilityMeasure SpinConfiguration) :
    (array fun i => (K i).follow (T i)).law ν =
      ((array K).law ν).bind (fun x => Law.array fun i => T i (x i)) := by
  rw [← law_follow]
  ext b
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun σ => congrArg (fun p : Law (I → B) => p.mass b)
    (Law.array_bind (fun i => (K i).kernel σ) T).symm

end Instrument
end UniqueCFT.Report
end
