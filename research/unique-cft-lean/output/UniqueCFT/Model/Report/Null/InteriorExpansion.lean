module

public import UniqueCFT.Model.Report.Null.FarUniform
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorSite
public import UniqueCFT.Lattice.Report.Arc.Far.InteriorGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Retain finitely many levels inside one marked ball of a
multipoint response. The translated outer marks and the two
independent scales can vary throughout the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open _root_.UniqueCFT.Radial (level)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Arc (Mark Local MeanContinuous Differential taper prod)
open Arc.Far
open scoped Classical TensorProduct

private theorem inside_estimate {N s p r : ℕ} {H R δ K W X Y : ℝ}
    (hH : 0 ≤ H) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hx : (δ*H)^N * X ≤ K * H^p * Y) (hy : Y ≤ W * H^r * R^s) :
    H^N * X ≤ (K*W/δ^N) * H^(p+r) * R^s := by
  apply le_of_mul_le_mul_left _ (pow_pos hδ N)
  rw [← mul_assoc,← mul_pow]
  refine hx.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_)
  rw [pow_add]
  field_simp

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {A B Y H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    {B₀ : Base B} {w : Radial.Weight} {a : Y} {q : B ⊗[ℝ] Radial.Space Y}
    {ι : Type*} [Fintype ι] {b : ℕ} {ℓ : Local B Y →ₗ[B] B}
    (L : ∀ e, Local B Y →ₗ[B] Mark B ↥(level hcf.1 e))
    (P : ∀ e, Mark B ↥(level hcf.1 e) →ₗ[B] Local B Y)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 850000 in
theorem interior_expansion
    (hlp : ∀ e v, L e (P e v) = v)
    (ho : ∀ e f, e ≠ f → (L e).comp (P f) = 0)
    (hL : let _ := localTopology Y; ∀ e, ScalarRead (L e))
    (hfo : ∀ m p : ℕ, ∃ d : ℕ, ∀ V : Local B Y, (∀ e ∈ Set.Icc (0:ℝ) d, L e V = 0) →
      FiniteOrder m p (fun k => Resampling.project B₀ w a q k V))
    (hℓ : MeanContinuous ℓ) (hz : ∀ X ∈ Resampling.extended B₀ w a q, ℓ X = 0)
    (hq : Resampling.RegularEnergy w a q) (l : B →ₗ[ℝ] ℝ)
    (D : Differential A B) (M : ι → Mark A H →ₗ[A] Local A Y)
    (T : ι → Module.End ℝ (Mark A H)) (v : ι → Mark A H) (V : Local B Y)
    (hb : 2 ≤ b) (i : ι) (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : ℕ, ∀ N : ℕ, ∃ d s : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ k r : ℕ, ∀ y : ι → Site, 1 ≤ δ * (b:ℝ)^k →
      (∀ t, (latticeRadius (y t):ℝ) ≤ C * (b:ℝ)^k) →
      (∀ t, t ≠ i → δ * (b:ℝ)^k ≤ (latticeRadius (y t-y i):ℝ)) →
      let u := fun t => ((T t)^k) (v t)
      let F := legs (fun t => D.lowerMap (M t)) (fun t => D.project.toLinearMap.rTensor _ (u t)) y
      let W := interior D (M i) (u i) V (taper hb r 0)
      ((b:ℝ)^k)^N *
        |l (ℓ (prod B Y (shiftA B Y (y i) W) (omitAt F i))) -
          ∑ e ∈ insert 3 (retainedLevels hμ hcf 0 d),
            l (ℓ (prod B Y (shiftA B Y (y i) (P e (L e W))) (omitAt F i)))| ≤
        K * ((b:ℝ)^k)^Q * ((b:ℝ)^r)^s := by
  have hm := InteriorSite.projected (i := i) (C := C) (δ := δ) hb a D M T v
  obtain ⟨p,hp⟩ := far_uniform hμ hcf (InteriorSite.sample hb) L P hlp ho hL hfo hm hℓ hz hq l
  obtain ⟨r₀,hr⟩ := interior_growth D (M i) (T i) (v i) V hb
  refine ⟨p+r₀,fun N => ?_⟩
  obtain ⟨d,t,K,hK,h₁⟩ := hp N
  obtain ⟨s,W,hW,h₂⟩ := hr t
  refine ⟨d,s,K*W/δ^N,by positivity,?_⟩
  intro k r y hg hy hd u F J
  let z : InteriorSite i b C δ := ⟨k,y,hg,hy,hd⟩
  have he := h₁ J z
  simp only [InteriorSite.sample,z,lower_legs,Arc.prod_comm (omitAt _ _)] at he
  exact inside_estimate (by positivity) hδ hK he (h₂ k r)

end UniqueCFT.Report.Null
end
