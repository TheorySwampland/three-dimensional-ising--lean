module

public import UniqueCFT.Observation.MaskInput
public import UniqueCFT.Observation.MaskMixture
public import UniqueCFT.Observation.MaskMirrorBound

/-! From the all-even sampled spins to the two symmetries of the
corrected increment. The observation coordinates are represented in
the physical L² space, so the mirror and the mask act on the same data. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory

/-- Reflection of the local input is the switched reflection of the
arrays. Both noise samples undergo the same isometry. -/
theorem switchInput_windowMirror {S T : Set Space} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {r : ℝ} {M : ℕ} {z : Index} {a : Fin 3}
    (h : ∀ᵐ x ∂windowMeasure r M z, reflect a r z x ∈ T ↔ x ∈ S)
    (Y W : Lp ℝ 2 (windowMeasure r M z)) :
    switchInput T (windowMirror a r M z Y) (windowMirror a r M z W) =
      windowMirror a r M z (switchInput S Y W) := by
  have hf := measurePreserving_window a r M z
  apply switchInput_comp hS hT hf
  filter_upwards [hf.quasiMeasurePreserving.ae h] with x hx
  simpa only [reflect_twice] using hx.symm

/-- Signal space on the local window of the physical cell. -/
abbrev WindowSignal (N M : ℕ) (p : Position) :=
  Lp ℝ 2 (windowMeasure (width N p.1) M p.2)

variable {I : Type*} {N M K R : ℕ} {s : Scale} {Δ : ℝ}
    {σ : I → Index → ℝ} {a : Fin 3} {b : Space}

/-- The signal vectors carried by the finite mixture represent the
sampled chart fields on the correct observation box. -/
def RepresentsChart (N M R : ℕ) (p : Position) (Δ : ℝ) (b : Space) (σ : I → Index → ℝ)
    (P : I → WindowSignal N M p) : Prop :=
  ∀ i, ⇑(P i) =ᵐ[windowMeasure (width N p.1) M p.2]
    chartSignal R Δ (center (width N p.1) p.2) b (σ i)

theorem RepresentsChart.flip {p : Position} {P : I → WindowSignal N M p}
    (hP : RepresentsChart N M R p Δ b σ P) (e : I → I)
    (he : ∀ i, σ (e i) = -σ i) (i : I) : P (e i) = -P i := by
  apply Lp.ext
  filter_upwards [hP (e i), hP i, Lp.coeFn_neg (P i)] with x hx hy hz
  rw [hx, he, chartSignal_neg, hz, Pi.neg_apply, Pi.neg_apply, hy]

theorem RepresentsChart.exchange (hN : s.N = N) (hM : s.M = M)
    (hL : layerRadius K = s.L) (hsmall : s.h * s.L ≤ 1 / 8)
    (hR : 0 < R) (hd : 4 * N ∣ R) (hb : sqLength b = s.h ^ 2) (ha : flipAxis a b = -b)
    (p : ↥(grid N K)) {P Q : I → WindowSignal N M p}
    (hP : RepresentsChart N M R p Δ b σ P) (hQ : RepresentsChart N M R p Δ (-b) σ Q)
    (e : I → I)
    (he : ∀ i j, σ (e i) (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) j) = σ i j)
    (i : I) :
    P (e i) = windowMirror a (width N p.val.1) M p.val.2 (Q i) := by
  have hm := measurePreserving_window a (width N p.val.1) M p.val.2
  have hinv := windowMirror_involutive a (width N p.val.1) M p.val.2
  apply hinv.injective
  rw [hinv]
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving (P (e i)) hm).trans
    ((hm.quasiMeasurePreserving.ae_eq_comp (hP (e i))).trans
      ((chartSignal_reflect_ae hN hM hL hsmall hR hd hb ha p Δ (he i)).trans (hQ i).symm))

namespace MaskedContrast

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype I]
    (D : MaskedContrast N M K Ω) {w : I → ℝ}

/-- The simultaneous reversal of spin, observed noise and auxiliary
noise leaves the local increment even. -/
theorem chart_even (p : ↥(grid N K)) {P Q : I → WindowSignal N M p}
    {Y W : Ω → WindowSignal N M p}
    (hD : ∀ S x, D.corrected p S x = Mixture.logContrast w P Q (switchInput S (Y x) (W x)))
    (hP : RepresentsChart N M R p Δ b σ P) (hQ : RepresentsChart N M R p Δ (-b) σ Q)
    (e : Equiv.Perm I) (hw : ∀ i, w (e i) = w i) (he : ∀ i, σ (e i) = -σ i)
    (τ : Ω → Ω) (hY : ∀ᵐ x ∂μ, Y (τ x) = -Y x) (hW : ∀ᵐ x ∂μ, W (τ x) = -W x) :
    ∀ᵐ x ∂μ, D.correctedIncrement p (τ x) = D.correctedIncrement p x := by
  apply D.correctedIncrement_mixture_even (Y := fun S x => switchInput S (Y x) (W x))
    p hD e hw (hP.flip e he) (hQ.flip e he)
  intro S hS
  filter_upwards [hY, hW] with x hy hw'
  rw [hy, hw', switchInput_neg hS]

/-- Reflection oddness at the microscopic scale. The signed model
exchange and mask permutation are consequences of the geometry. -/
theorem chart_odd (hN : s.N = N) (hM : s.M = M)
    (hL : layerRadius K = s.L) (hsmall : s.h * s.L ≤ 1 / 8)
    (hR : 0 < R) (hd : 4 * N ∣ R) (hb : sqLength b = s.h ^ 2) (ha : flipAxis a b = -b)
    (p : ↥(grid N K)) (ho : p.val.2 ∈ ordinary N M p.val.1)
    {P Q : I → WindowSignal N M p} {Y W : Ω → WindowSignal N M p}
    (hD : ∀ S x, D.corrected p S x = Mixture.logContrast w P Q (switchInput S (Y x) (W x)))
    (hP : RepresentsChart N M R p Δ b σ P) (hQ : RepresentsChart N M R p Δ (-b) σ Q)
    (e : Equiv.Perm I) (hw : ∀ i, w (e i) = w i)
    (he : ∀ i j, σ (e i) (mirrorIndex a (evenIndex (centerLabel N R p.val.1 p.val.2)) j) = σ i j)
    (τ : Ω → Ω)
    (hY : ∀ᵐ x ∂μ, Y (τ x) = windowMirror a (width N p.val.1) M p.val.2 (Y x))
    (hW : ∀ᵐ x ∂μ, W (τ x) = windowMirror a (width N p.val.1) M p.val.2 (W x)) :
    ∀ᵐ x ∂μ, D.correctedIncrement p (τ x) = -D.correctedIncrement p x := by
  have hn : 0 < N := by exact_mod_cast (hN ▸ s.N_pos : (0 : ℝ) < N)
  have hb' : sqLength (-b) = s.h ^ 2 := by
    simpa only [sqLength, neg_dotProduct, dotProduct_neg, neg_neg] using hb
  have ha' : flipAxis a (-b) = - -b := by rw [flipAxis_neg, ha]
  have hP' : RepresentsChart N M R p Δ (- -b) σ P := by rwa [neg_neg]
  apply D.correctedIncrement_mixture_odd (Y := fun S x => switchInput S (Y x) (W x))
    hn a p ho hD (windowMirror a (width N p.val.1) M p.val.2) e hw
    (RepresentsChart.exchange hN hM hL hsmall hR hd hb ha p hP hQ e he)
    (RepresentsChart.exchange hN hM hL hsmall hR hd hb' ha' p hQ hP' e he)
  intro S T hS hT hst
  filter_upwards [hY, hW] with x hy hw'
  rw [hy, hw']
  exact switchInput_windowMirror hS hT hst _ _

end MaskedContrast

end UniqueCFT.Observation.Tiling
end
