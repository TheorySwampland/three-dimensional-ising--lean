module

public import UniqueCFT.Conformal.Radial.MirrorWindow
public import UniqueCFT.Conformal.Radial.EvenApprox
public import UniqueCFT.Analysis.Signed.Convergence

/-! First-moment mixing on completed field records in the two parity
sectors. Both exponents come from the same lattice comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Gap

open Coupling MeasureTheory Filter Signed
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ C : ℝ}

theorem pair_ae {x y : Ambient μ} {F H : TemperedField → ℝ}
    (hx : x =ᵐ[μ.toMeasure] F) (hy : y =ᵐ[μ.toMeasure] H) (hp : Pair μ.toMeasure C F H) :
    Pair μ.toMeasure C x y := by
  have hu : (fun ω => |x ω|) =ᵐ[μ.toMeasure] (fun ω => |F ω|) :=
    hx.mono fun _ h => congrArg abs h
  have hv : (fun ω => |y ω|) =ᵐ[μ.toMeasure] (fun ω => |H ω|) :=
    hy.mono fun _ h => congrArg abs h
  have hz : (fun ω => x ω * y ω) =ᵐ[μ.toMeasure] (fun ω => F ω * H ω) :=
    hx.mul hy
  rw [Pair,cov,size,size,integral_congr_ae hz,integral_congr_ae hx,integral_congr_ae hy,
    integral_congr_ae hu,integral_congr_ae hv]
  exact hp

theorem exists_lp_bound (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) :
    ∃ (b C : ℝ), 0 < b ∧ 0 < C ∧ 1 < 2*Δ ∧ ∀ {s : ℝ}, 0 < s → b*s < 1/4 →
      ∀ {x y : Ambient μ}, x ∈ localSpace μ (inside s) → y ∈ localSpace μ (outside 1) →
      spinLp hμ x = x → ∀ j : ℝ, (j = 0 ∨ (j = 1 ∧ invertLp hμ x = -x)) →
      Pair μ.toMeasure (C * (s/(1/4)) ^ (2*Δ+j)) x y := by
  obtain ⟨b,C,hb,hC,hΔ,h⟩ := exists_window_bound hμ hs
  refine ⟨b,C,hb,hC,hΔ,?_⟩
  intro s h₁ hsep x y hx hy he j hj
  obtain ⟨g,hg,hH⟩ := approx hy
  rcases hj with rfl|⟨rfl,ho⟩
  · obtain ⟨f,hf,hF⟩ := approx_even hμ hx he
    refine pair_of_tendsto hf hg (Eventually.of_forall fun n => ?_)
    obtain ⟨F,hFW,hFE,hFx⟩ := hF n
    obtain ⟨H,hHW,hHy⟩ := hH n
    exact pair_ae hFx hHy (h h₁ hsep hFW hHW hFE 0 (.inl rfl))
  · obtain ⟨f,hf,hF⟩ := approx_odd hμ hx he ho
    refine pair_of_tendsto hf hg (Eventually.of_forall fun n => ?_)
    obtain ⟨F,hFW,hFE,hFO,hFx⟩ := hF n
    obtain ⟨H,hHW,hHy⟩ := hH n
    exact pair_ae hFx hHy (h h₁ hsep hFW hHW hFE 1 (.inr ⟨rfl,hFO⟩))

end UniqueCFT.Radial.Gap
end
