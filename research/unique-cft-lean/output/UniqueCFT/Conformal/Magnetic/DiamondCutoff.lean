module

public import UniqueCFT.Conformal.Magnetic.LocalFlow
public import UniqueCFT.Conformal.Magnetic.TimeCutoff
import Mathlib.Tactic.Positivity

/-! A time-zero operator lies in a common small disk. Smearing its
translates fits each of two standard diamonds. Modular automorphisms
then keep both finite differences inside the enclosing algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Diamond.Domain Filter MeasureTheory UniqueCFT.Modular.Inclusion
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def TimeFits (U : OneParameterUnitaryGroup E) (h : ℝ)
    (L P : VonNeumannAlgebra E) : Prop :=
  ∀ s : ℝ, |s| ≤ 1 → ∀ A ∈ L,
    (U.U (h*s)).comp (A.comp (U.U (-(h*s)))) ∈ P

variable {Ω : E} {U : OneParameterUnitaryGroup E}
    {L M P Q : ℝ → VonNeumannAlgebra E} {x : ℝ → E} {g : ℝ → ℝ}
    {f : ℝ → ℝ} {A : ℝ → E →L[ℂ] E}

theorem TimeFits.mem {h : ℝ} {L P : VonNeumannAlgebra E}
    (ht : TimeFits U h L P) (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ s ∈ tsupport f, |s| ≤ 1) {A : E →L[ℂ] E} (ha : A ∈ L) :
    timeCutoff U hf hc h A ∈ P :=
  timeCutoff_mem U hf hc fun s hu => ht s (hs s hu) A ha

theorem cutoff_of_diamonds (hv : ∀ t, U.U t Ω = Ω)
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : ∀ s ∈ tsupport f, |s| ≤ 1)
    (ha : ∀ᶠ h : ℝ in 𝓝[>] 0, A h ∈ L h ∧ IsSelfAdjoint (A h))
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖A h‖ ≤ g h * (1 + |Real.log h|))
    (hr : Stencil.Rapid (fun h => ‖A h Ω - x h‖))
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (P h) Ω ∧ TimeFits U h (L h) (P h) ∧ P h ≤ M h)
    (hq : ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (Q h) Ω ∧ TimeFits U h (L h) (Q h) ∧ Q h ≤ M h) :
    Cutoff Ω M g (fun h => window U f h (x h)) (localFlow Ω P) (localFlow Ω Q)
      (fun h => timeCutoff U hf hc h (A h)) where
  norm_bound := by
    have hn : 0 ≤ ∫ s : ℝ, |f s| := integral_nonneg fun _ => abs_nonneg _
    refine ⟨(∫ s : ℝ, |f s|) + 1, by positivity, ?_⟩
    filter_upwards [hb] with h hh
    rw [mul_assoc]
    exact (timeCutoff_norm U hf hc _ _).trans
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) hh (norm_nonneg _) (by positivity))
  rapid := timeCutoff_rapid U hf hc hv hr
  self := ha.mono fun h hA => timeCutoff_self U hf hc h hA.2
  plus := by
    filter_upwards [ha, hp] with h hA hP
    exact fun t => hP.2.2 (localFlow_mem hP.1 (hP.2.1.mem hf hc hs hA.1) t)
  minus := by
    filter_upwards [ha, hq] with h hA hQ
    exact fun t => hQ.2.2 (localFlow_mem hQ.1 (hQ.2.1.mem hf hc hs hA.1) t)

theorem boundedDerivative_of_diamonds
    {v Y : ℝ → E} {ε : ℝ}
    (hg : Stencil.PowerControl g) (he : 0 < ε)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (P h) Ω)
    (hq : ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (Q h) Ω)
    (hu : SmoothOrbit (localFlow Ω P) v g)
    (hv : SmoothOrbit (localFlow Ω Q) v g)
    (ha : Cutoff Ω M g v (localFlow Ω P) (localFlow Ω Q) A)
    (hy : ∀ᶠ h : ℝ in 𝓝[>] 0, Y h =
      tangent (localFlow Ω P) v h - tangent (localFlow Ω Q) v h) :
    BoundedDerivative Ω M g Y ε :=
  boundedDerivative_of_orbits hg he hu hv (hp.mono fun _ hh => localFlow_vacuum hh)
    (hq.mono fun _ hh => localFlow_vacuum hh) ha hy

end UniqueCFT.Magnetic
end
