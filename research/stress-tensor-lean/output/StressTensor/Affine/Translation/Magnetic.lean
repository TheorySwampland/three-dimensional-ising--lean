module

public import StressTensor.Affine.Translation.Covariance
public import StressTensor.Affine.Translation.Moving

/-! Uniform bounds on magnetic observations at fixed physical width.
These estimates do not require the magnetic windows to be separated
from each other or from a reveal cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (arm arm_pos size)
open UniqueCFT.Observation
open Contact (coarseSide_pos physicalBox)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ R h : ℝ} {m : ℕ}

abbrev magneticSample (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (R h a : ℝ) :=
  Ward.sample (physicalBox R a) (strength ν (width h a)) (weights z a f)

theorem magnetic_mean (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) (f : Fin m → RealTest) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ a : ℝ in 𝓝[>] 0,
      |∫ x, magneticSample ν z f R h a x ∂law ν (physicalBox R a)| ≤ P := by
  obtain ⟨C,hC,hpow⟩ := Ward.sample_power ν m 1 (by decide)
  obtain ⟨P,hP,hp⟩ := mesh_weights hc hR hh hh' f
  refine ⟨Real.sqrt C * (6*P)^m,by positivity,?_⟩
  filter_upwards [hp,mesh_geometry hR hh hh' zero_lt_one] with a hw hg
  obtain ⟨B,hB,hp',hm,_⟩ := hw
  let D := physicalBox R a
  let s := width h a
  let n := radius R a
  have hs : 0 < s := coarseSide_pos h a⁻¹
  have hn : s ≤ n := hg.2.1
  have hf := Ward.sample_l2 ν D (strength ν s) (weights z a f)
  have h₂ : L2Bound (law ν D) (magneticSample ν z f R h a) (Real.sqrt C * (6*P)^m) := by
    refine L2Bound.of_integral_le hf (by positivity) ?_
    have hu := hpow s n hs hn D (Finset.Subset.refl _) (fun _ => 6*B) (fun _ => by positivity)
      (weights z a f) (fun i => Ward.budget_box (hs.trans_le hn) (fun x _ => hm i x))
    simp only [Nat.mul_one, sq_abs, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hu
    have hq := arm_pos ν n
    have he : 6*B*(n:ℝ)^3*arm ν n ≤ 6*P := by
      rw [mul_assoc 6 B, mul_assoc 6]
      exact mul_le_mul_of_nonneg_left hp' (by norm_num)
    rw [mul_pow, Real.sq_sqrt hC.le]
    exact hu.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) he _) _) hC.le)
  have ho : L2Bound (law ν D) (fun _ => 1) 1 :=
    L2Bound.of_integral_le (memLp_const _) zero_le_one (by simp)
  simpa only [mul_one] using Local.pair_l2 h₂ ho

theorem physical_score (hc : IsMagneticCFTLimit ν z μ W Δ) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) (f : Fin m → RealTest) :
    ∃ p : ℝ → ℝ, Tendsto p (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ (o : Site) (A : Active R h a o) (i : Fin 3),
      |∫ x, sampleScore ν (strength ν (width h a)) (activeMask R h a o A)
        (translation (width h a) i) x * magneticSample ν z f R h a x
        ∂law ν (physicalBox R a)| ≤ p a := by
  obtain ⟨η,κ,C,hη,hκ,hC,hp⟩ := exists_window_power ν m
  obtain ⟨P,hP,hb⟩ := mesh_weights hc hR hh hh' f
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (width_limit hh)
  refine ⟨fun a => C*(width h a:ℝ)^(-κ)*P^m,?_,?_⟩
  · simpa only [Function.comp_apply, mul_zero, zero_mul] using
      (((tendsto_rpow_neg_atTop hκ).comp ht).const_mul C).mul_const (P^m)
  filter_upwards [hb,mesh_geometry hR hh hh' hη,(width_limit hh).eventually hp]
    with a hw hg hu o A i
  obtain ⟨B,hB,hp',hm,hl⟩ := hw
  have hi := hu _ hg.2.1 hg.2.2.1 o A i B (weights z a f) hB
    (fun j x _ => hm j x) (fun j x _ y _ => hl j x y)
  have ha := arm_pos ν (radius R a)
  rw [magneticSample, sample_integral]
  exact hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp' m)
    (by positivity))

theorem physical_mean (ν : CriticalState) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h < 1) :
    ∃ p : ℝ → ℝ, Tendsto p (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ (o : Site) (A : Active R h a o) (i : Fin 3),
      size ν (meanScore ν (physicalBox R a) (strength ν (width h a))
        (translation (width h a) i) 0 (activeMask R h a o A)) ≤ p a := by
  obtain ⟨η,κ,C,hη,hκ,_,hp⟩ := exists_unweighted_power ν
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (width_limit hh)
  refine ⟨fun a => C*(width h a:ℝ)^(-κ),?_,?_⟩
  · simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop hκ).comp ht).const_mul C
  filter_upwards [mesh_geometry hR hh hh' hη,(width_limit hh).eventually hp] with a hg hu o A i
  exact hu _ hg.2.1 hg.2.2.1 o A i

end StressTensor.Affine.Translation
end

