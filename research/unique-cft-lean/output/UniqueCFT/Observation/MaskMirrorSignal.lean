module

public import UniqueCFT.Observation.MaskMirrorSample
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! The corrected signal on the physical observation box. Its spatial
mirror is an actual linear isometry on the space of deterministic
signals, including after sampling on the all-even microscopic lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory

/-- Volume restricted to the physical observation box. -/
def windowMeasure (r : ℝ) (M : ℕ) (z : Index) : Measure Space :=
  volume.restrict (Window r M z)

theorem measurePreserving_window (a : Fin 3) (r : ℝ) (M : ℕ) (z : Index) :
    MeasurePreserving (reflect a r z) (windowMeasure r M z) (windowMeasure r M z) := by
  have he : reflect a r z ⁻¹' Window r M z = Window r M z := by
    ext x
    exact ⟨fun h => by simpa using reflect_mem_window a h, reflect_mem_window a⟩
  have ht := (measurePreserving_reflect a r z).restrict_preimage (measurableSet_window r M z)
  rw [he] at ht
  exact ht

/-- The pullback action on the deterministic signal space. -/
def windowMirror (a : Fin 3) (r : ℝ) (M : ℕ) (z : Index) :
    Lp ℝ 2 (windowMeasure r M z) →ₗᵢ[ℝ] Lp ℝ 2 (windowMeasure r M z) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_window a r M z)

theorem windowMirror_involutive (a : Fin 3) (r : ℝ) (M : ℕ) (z : Index) :
    Function.Involutive (windowMirror a r M z) := by
  intro f
  have h := measurePreserving_window a r M z
  change Lp.compMeasurePreserving _ h (Lp.compMeasurePreserving _ h f) = f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have he : reflect a r z ∘ reflect a r z = id := funext (reflect_twice a r z)
  simpa only [he] using Lp.compMeasurePreserving_id_apply f

/-- A scalar sampled spin observable. The configuration may include its
normalization factor and the constant observation strength of the layer. -/
def chartSignal (R : ℕ) (Δ : ℝ) (z b : Space) (σ : Index → ℝ) (x : Space) : ℝ :=
  centeredDenom z b x ^ (-Δ) * σ (sampleSite R (centeredMap z b x))

theorem chartSignal_neg (R : ℕ) (Δ : ℝ) (z b : Space) (σ : Index → ℝ) :
    chartSignal R Δ z b (-σ) = -chartSignal R Δ z b σ := by
  funext x
  simp only [chartSignal, Pi.neg_apply, mul_neg]

variable {N M K R : ℕ} {s : Scale} {a : Fin 3} {b : Space} {σ τ : Index → ℝ}

/-- The microscopic signal with reflected spins and the unreflected one
at opposite sign agree after spatial reflection of the observation. -/
theorem chartSignal_reflect_ae (hN : s.N = N) (hM : s.M = M)
    (hL : layerRadius K = s.L) (hsmall : s.h * s.L ≤ 1 / 8)
    (hR : 0 < R) (hd : 4 * N ∣ R) (hb : sqLength b = s.h ^ 2) (ha : flipAxis a b = -b)
    (p : ↥(grid N K)) (Δ : ℝ)
    (hτ : ∀ i, τ (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) i) = σ i) :
    let r := width N p.val.1
    let c := center r p.val.2
    chartSignal R Δ c b τ ∘ reflect a r p.val.2 =ᵐ[windowMeasure r M p.val.2]
      chartSignal R Δ c (-b) σ := by
  filter_upwards [ae_sampleSite_centeredMap_reflect hN hM hL hsmall hR hd hb ha p] with x hx
  simp only [Function.comp_apply, chartSignal, centeredDenom_reflect ha, hx, hτ]

/-- Exchange of the two signs in L². The identity is independent of all
choices of representatives on mesh faces. -/
theorem chartSignal_mirror (hN : s.N = N) (hM : s.M = M)
    (hL : layerRadius K = s.L) (hsmall : s.h * s.L ≤ 1 / 8)
    (hR : 0 < R) (hd : 4 * N ∣ R) (hb : sqLength b = s.h ^ 2) (ha : flipAxis a b = -b)
    (p : ↥(grid N K)) (Δ : ℝ)
    (hτ : ∀ i, τ (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) i) = σ i)
    (h₁ : MemLp (chartSignal R Δ (center (width N p.val.1) p.val.2) b τ)
      2 (windowMeasure (width N p.val.1) M p.val.2))
    (h₂ : MemLp (chartSignal R Δ (center (width N p.val.1) p.val.2) (-b) σ)
      2 (windowMeasure (width N p.val.1) M p.val.2)) :
    h₁.toLp _ = windowMirror a (width N p.val.1) M p.val.2 (h₂.toLp _) := by
  rw [← (windowMirror_involutive a (width N p.val.1) M p.val.2) (h₁.toLp _)]
  apply congrArg
  exact MemLp.toLp_congr (h₁.comp_measurePreserving (measurePreserving_window _ _ _ _)) h₂
    (chartSignal_reflect_ae hN hM hL hsmall hR hd hb ha p Δ hτ)

end UniqueCFT.Observation.Tiling
end
