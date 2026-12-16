module

public import UniqueCFT.Lattice.Report.Collar.Jensen
public import UniqueCFT.Lattice.Report.Collar.Level

/-! One noisy observation may use sites outside the smaller target record.
Only signed pairings and a single-copy square contraction are needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

variable {ν : CriticalState} {A S T H K : Finset Site} {E : Type*}
    {d : E → E → ℝ} {R : Averaging (Pattern A) E d} {s : SpinConfiguration → E}
    {C ε : ℝ}

/-- One step of replacing an arbitrary microscopic test, including
joint dependence on all spins at the opposite endpoint. -/
structure Channel (ν : CriticalState) (A S T : Finset Site) {d : E → E → ℝ}
    (R : Averaging (Pattern A) E d) (s : SpinConfiguration → E) (ε : ℝ) : Prop where
  inner : A ⊆ S
  reads : UniqueCFT.Transfer.Reads S s
  square : ∀ f : Pattern A → ℝ, (∀ a, |f a| ≤ 1) →
    (∫ σ, (R.value (s σ) f)^2 ∂ν.val.toMeasure) ≤
      ∫ σ, f (readPattern A σ)^2 ∂ν.val.toMeasure
  replace : ∀ F : SpinConfiguration → Pattern A → ℝ, UniqueCFT.Transfer.Reads T F → (∀ σ a, |F σ a| ≤ 1) →
    |∫ σ, F σ (readPattern A σ) - R.value (s σ) (F σ) ∂ν.val.toMeasure| ≤ ε

theorem Channel.square_mean (h : Channel ν A S T R s ε)
    {f : Pattern A → ℝ} (hf : ∀ a, |f a| ≤ 1) :
    (microscopic ν S).mean (fun x => (R.value (UniqueCFT.Transfer.record s x) f)^2) ≤
      (microscopic ν A).mean (fun a => f a ^ 2) := by
  rw [micro_mean ν S, micro_mean ν A]
  simp_rw [h.reads.record_eq]
  exact h.square f hf

section Gaussian

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

theorem channel_of_screen (h : Screen ν S H T
    (spinAverage ν K s (readPattern A)) (readPattern A) s C ε)
    (ha : A ⊆ S) (hk : S ⊆ K) :
    Channel ν A S T (spinAverage ν K s (readPattern A)) s (C * ε) := by
  refine ⟨ha, h.signal, fun _ hf => spinAverage_sq ν (h.signal.mono hk)
    (h.label.mono hk) hf, ?_⟩
  intro F hF hf
  have hc : SpinLocal T (fun _ => (1 : ℝ)) := fun _ _ _ => rfl
  simpa only [one_mul] using h.replace hF hf hc (fun _ => by simp)

theorem channel_of_reportGap (h : ReportGap ν K A H s ε)
    (ha : A ⊆ S) (hk : S ⊆ K) (hh : H ⊆ K) (hs : UniqueCFT.Transfer.Reads S s)
    (hcut : Entropy.Transfer.Separates ν.val S H T)
    (hc : 0 < C) (ho : CrossRatioBound (pair ν.val H T) C) :
    Channel ν A S T (spinAverage ν K s (readPattern A)) s (C * ε) :=
  channel_of_screen (h.screen ha hk hh hs hcut hc ho) ha hk

end Gaussian

end UniqueCFT.Report.Collar
end
