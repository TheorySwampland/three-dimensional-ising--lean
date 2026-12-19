module

public import StressTensor.IsingIII.Tilt.Basic

/-! The finite transformation of each letter in a specified word.
The same choices can be reused when extra letters are prefixed to it.
The number of components may depend on the letter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

structure Channel (Λ : Type*) where
  m : ℕ
  k : Fin m → Λ
  d : Fin m → ℂ → ℂ
  analytic : ∀ b, AnalyticAt ℂ (d b) 0

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {n : ℕ} {l : Fin n → Λ}
    {v : Circle}

def evaluate (s : Fin n → Channel Λ) (z : ℂ) (f : (Fin n → Λ) → ℂ) : ℂ :=
  ∑ a : ∀ i, Fin (s i).m, (∏ i, (s i).d (a i) z) * f (fun i => (s i).k (a i))

/-- One common real parameter neighborhood suffices for a finite word. -/
def Action (J : JointField 2 H Λ) (v : Circle) (U : ℝ → H ≃ₗᵢ[ℂ] H)
    (l : Fin n → Λ) (s : Fin n → Channel Λ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝 0, ∀ i,
    Transforms J (U t) (L v t) (l i) (s i).k (fun b => (s i).d b t)

theorem exists_action {U : ℝ → H ≃ₗᵢ[ℂ] H}
    (h : ∀ a, FiniteAction J v U a) (l : Fin n → Λ) :
    ∃ s, Action J v U l s := by
  choose m k d hd he using fun i => h (l i)
  exact ⟨fun i => ⟨m i, k i, d i, hd i⟩, eventually_all.mpr he⟩

theorem Action.cons {U : ℝ → H ≃ₗᵢ[ℂ] H} {s : Fin n → Channel Λ} (ha : Action J v U l s)
    {a : Λ} {c : Channel Λ}
    (hc : ∀ t : ℝ, Transforms J (U t) (L v t) a c.k (fun b => c.d b t)) :
    Action J v U (Fin.cons a l) (Fin.cons c s) := by
  filter_upwards [ha] with t ht i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hc t
  exact ht j

theorem analytic_radius (s : Fin n → Channel Λ) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → ∀ i b, AnalyticAt ℂ ((s i).d b) z := by
  have he : ∀ᶠ z : ℂ in 𝓝 0, ∀ i b, AnalyticAt ℂ ((s i).d b) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun b =>
      ((s i).analytic b).eventually_analyticAt
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨r, hr, fun z hz => hd (by rwa [dist_zero_right])⟩

end StressTensor.IsingIII.Tilt
end
