module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryCone

/-! A regular Schwartz extension of the insertion formula. The value
away from the positive cone is arbitrary. The two curves correspond
to displacing the insertion in Euclidean and real time respectively. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set
open QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

def realPhase (t p : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * (p : ℂ))

structure Insertion where
  test : {m : ℕ} → RealTest → ℝ → ℝ → ℝ → ℝ → Test 2 m → Test 2 (m+1)
  formula : ∀ {m : ℕ} (f : RealTest) (s t : ℝ) {c b : ℝ}, 0 < c → 0 < b →
    ∀ (ψ : Test 2 m) (ξ : Config 2 (m+1)), PositiveMomenta ξ →
      physics (test f s t c b ψ) ξ = realPhase t (ξ 0 0) * insertFrequency f s c b ψ ξ
  euclidean : ∀ {m : ℕ} (f : RealTest), HasCompactSupport (f : Point 2 → ℝ) →
    ∀ (s : ℝ) {c b : ℝ}, 0 < c → 0 < b → ∀ ψ : Test 2 m,
    ContinuousAt (fun τ : ℝ => test f s 0 (c+τ) (b-τ) ψ) 0
  real : ∀ {m : ℕ} (f : RealTest), HasCompactSupport (f : Point 2 → ℝ) →
    ∀ {c b : ℝ}, 0 < c → 0 < b → ∀ ψ : Test 2 m,
    Continuous (fun s => test f s s c b ψ)
  compact : ∀ {m : ℕ} (f : RealTest), HasCompactSupport (f : Point 2 → ℝ) →
    ∀ {c b : ℝ}, 0 < c → 0 < b → ∀ ψ : Test 2 m,
    HasCompactSupport (fun s => test f s s c b ψ)

theorem Insertion.euclideanOn (J : Insertion) {m : ℕ} {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (s c b : ℝ) (ψ : Test 2 m) :
    ContinuousOn (fun τ : ℝ => J.test f s 0 (c+τ) (b-τ) ψ) (Ioo (-c) b) := by
  intro τ hτ
  have hc : 0 < c+τ := by linarith [hτ.1]
  have hb : 0 < b-τ := sub_pos.mpr hτ.2
  have hh : ContinuousAt (fun x : ℝ => x-τ) τ := by fun_prop
  have he := (J.euclidean f hf s hc hb ψ).comp_of_eq hh (sub_self τ)
  apply ContinuousAt.continuousWithinAt
  convert he using 1
  funext x
  simp only [Function.comp_apply]
  rw [show c + τ + (x - τ) = c + x by ring, show b - τ - (x - τ) = b - x by ring]

end UniqueCFT.GNS.Spectrum.Wick
end
