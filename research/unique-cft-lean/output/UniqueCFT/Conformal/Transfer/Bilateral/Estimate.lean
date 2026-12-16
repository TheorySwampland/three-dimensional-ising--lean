module

public import UniqueCFT.Conformal.Transfer.Bilateral.Product
public import UniqueCFT.Conformal.Transfer.Bilateral.Projection
public import UniqueCFT.Lattice.Transfer.TwoLimit

/-! Selecting one family of bounded local lattice witnesses with
vanishing error. The family is chosen before any of the two remote
probes or either plane prediction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.Bilateral

open MeasureTheory Filter Metric Entropy Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer (planeFunction reflectSpin reflectedError TwoSided farAbove)
open UniqueCFT.Transfer.Disk (inside outside)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {S V : ℕ → Finset PlaneSite} {z : ℂ} {h C K : ℝ}
    {hs : ∀ n, S n ⊆ V n} {X : ∀ n, Matrix (Pattern (S n)) (Pattern (S n)) ℝ}

def error (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem error_tendsto : Tendsto error atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def Estimate (ν : CriticalState) {S V : Finset PlaneSite} (hs : S ⊆ V)
    (X : Matrix (Pattern S) (Pattern S) ℝ) (D : Site → Prop)
    (K ε : ℝ) (W : SpinConfiguration → ℝ) : Prop :=
  ∀ (T H : Finset Site), (∀ i ∈ T, D i) → (∀ j ∈ H, D j) →
    ∀ F G : SpinConfiguration → ℝ, SpinLocal T F → SpinLocal H G →
    (∀ σ, |F σ| ≤ 1) → (∀ σ, |G σ| ≤ 1) →
    ∀ f g : Pattern V → ℝ, (∀ u, |f u| ≤ 1) → (∀ u, |g u| ≤ 1) →
    |(∫ σ, F σ * W σ * G (reflectSpin σ) ∂ν.val.toMeasure) -
      ∫ σ, planeFunction f σ * planeFunction (Single.act ν hs X g) σ ∂ν.val.toMeasure| ≤
        K * (reflectedError ν F (planeFunction f) + reflectedError ν G (planeFunction g)) + ε

theorem select
    (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, TwoSided ν (hs n) (X n)
      (inside a z h n) (outside a z h n) C K ε) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∃ W : ℕ → SpinConfiguration → ℝ,
      (∀ j, SpinLocal (inside (a ∘ m) z h j) (W j)) ∧
      (∀ j σ, |W j σ| ≤ C * K) ∧
      ∀ j, Estimate ν (hs (m j)) (X (m j)) (outside a z h (m j)) K (error j) (W j) := by
  choose m hm ht using fun j => ((eventually_ge_atTop j).and
    (H (error j) (by unfold error; positivity))).exists
  choose W hw hb he using ht
  exact ⟨m,tendsto_atTop_mono hm tendsto_id,W,hw,hb,he⟩

variable (r : UniqueCFT.Transfer.Realization ν p a μ)
    (hh : 0 < h) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {W : ℕ → SpinConfiguration → ℝ}

include r hh hm in
theorem probe_local (F : Probe (farAbove z h)) :
    ∀ᶠ j in atTop, ∃ T : Finset Site, (∀ i ∈ T, outside a z h (m j) i) ∧
      SpinLocal T (F.row (ν := ν) (p := p) (a := a) (m j)) := by
  filter_upwards [hm.eventually (r.limit.1.2.eventually_le_const hh)] with j hj
  have hp := r.limit.1.1 (m j)
  obtain ⟨T,ht,hl⟩ := F.localize ν p _ hp
  exact ⟨T,fun i hi => (UniqueCFT.Transfer.Disk.far_le hp hj (ht i hi)).1,hl⟩

end UniqueCFT.StripWindow.Interior.Bilateral
end
