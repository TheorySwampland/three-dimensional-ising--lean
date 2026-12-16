module

public import UniqueCFT.Conformal.Pressure.Axis
public import UniqueCFT.Entropy.Pressure.Product

/-! The finite detector problem as a half-sided translation problem
on one fixed Hilbert space. The set of purifications depends only on
the cut and the joint state. In particular it is independent of the
direction of translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra Filter Set MeasureTheory
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F M N : VonNeumannAlgebra H} {Ω : H} {U : Flow (Motion H)} {A : TubeAxis H}

/-- All vector realizations of one fixed normal state on the given cut. -/
def copies (M : VonNeumannAlgebra H) (ψ : H) : Set H :=
  {ξ | ‖ξ‖ = 1 ∧ ∀ X ∈ M, expect ξ X = expect ψ X}

theorem copies_anti (ψ : H) (hm : N ≤ M) : copies M ψ ⊆ copies N ψ :=
  fun _ h => ⟨h.1, fun X hx => h.2 X (hm hx)⟩

theorem mem_copies (M : VonNeumannAlgebra H) {ψ : H} (hp : ‖ψ‖ = 1) :
    ψ ∈ copies M ψ := ⟨hp, fun _ _ => rfl⟩

/-- The energy infimum in the modular-time normalization. -/
def minimum (M : VonNeumannAlgebra H) (ψ : H) (A : TubeAxis H) : ℝ≥0∞ :=
  ⨅ ξ ∈ copies M ψ, ENNReal.ofReal (2 * Real.pi) * cost A ξ

theorem minimum_mono (ψ : H) (A : TubeAxis H) (hm : N ≤ M) :
    minimum N ψ A ≤ minimum M ψ A :=
  le_iInf fun ξ => le_iInf fun hx =>
    iInf_le_of_le ξ (iInf_le _ (copies_anti ψ hm hx))

/-- Resolvent formulation of the relative entropy of the two vectors. -/
def reading (M : VonNeumannAlgebra H) (Ω ψ : H) (U : Flow (Motion H)) (t : ℝ) : ℝ :=
  FiniteChain.relative (conjugate (U t) M) (expect ψ) (expect Ω)

/-- Right pressure using the energy infimum at the initial algebra. -/
def RightVariation (M : VonNeumannAlgebra H) (Ω ψ : H) (U : Flow (Motion H))
    (A : TubeAxis H) : Prop :=
  Tendsto (fun s : ℝ => ENNReal.ofReal ((reading M Ω ψ U 0 - reading M Ω ψ U s) / s))
    (𝓝[>] 0) (𝓝 (minimum M ψ A))

variable {n : ℕ} [NeZero n] (e : Chart F n)

theorem HST.extend (h : HST M Ω U A) (hd : e.spectrum.Diagonal Ω) (hp : Apart M F) :
    HST (algebra n M) (reference e Ω) (liftFlow n U) (liftAxis n A) where
  unit := norm_reference e h.unit hd
  cyclic := reference_cyclic e h.cyclic hp
  dual := reference_dual e h.cyclic h.dual hp
  fix t := move_reference e (h.fix t)
  positive := liftAxis_real h.positive n
  half t ht := by
    change conjugate (move n (U t)) _ ≤ _
    rw [conjugate_algebra]
    exact algebra_mono n (h.half t ht)

/-- The same two vectors give the original information at every
nonnegative parameter, with an absolutely integrable score. -/
theorem HST.detector (h : HST M Ω U A) (hd : e.spectrum.Diagonal Ω) (hp : Apart M F)
    {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (Kosaki.integrand (FiniteChain.score
      (conjugate (liftFlow n U s) (algebra n M)) (expect (joint e Ω)) (expect (reference e Ω))))
      (Ioi 0) ∧
    reading (algebra n M) (reference e Ω) (joint e Ω) (liftFlow n U) s =
      mutualInfo Ω F (conjugate (U s) M) := by
  have he : conjugate (liftFlow n U s) (algebra n M) = algebra n (conjugate (U s) M) :=
    conjugate_algebra n (U s) M
  rw [reading, he]
  exact relative_information e h.unit hd (hp.mono (h.half s hs) le_rfl)

/-- A right-variation identity for the amplified pair transfers
directly to the original mutual information. -/
theorem HST.detector_limit (h : HST M Ω U A) (hd : e.spectrum.Diagonal Ω) (hp : Apart M F)
    (hv : RightVariation (algebra n M) (reference e Ω) (joint e Ω)
      (liftFlow n U) (liftAxis n A)) :
    Tendsto (fun s : ℝ =>
      ENNReal.ofReal ((mutualInfo Ω F M - mutualInfo Ω F (conjugate (U s) M)) / s))
      (𝓝[>] 0) (𝓝 (minimum (algebra n M) (joint e Ω) (liftAxis n A))) := by
  have h₀ := (h.detector e hd hp (s := 0) le_rfl).2
  rw [Flow.zero, conjugate_one] at h₀
  apply Tendsto.congr' _ hv
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [h₀, (h.detector e hd hp (le_of_lt hs)).2]

end UniqueCFT.Entropy.Pressure
end
