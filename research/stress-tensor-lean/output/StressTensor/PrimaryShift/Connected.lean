module

public import StressTensor.PrimaryShift.Geometry

/-! Uniform bound for the connected magnetic-pair correlation in a
background of any finite number of separated magnetic and stress points. -/

@[expose] public section
noncomputable section
namespace StressTensor.PrimaryShift

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Mixing UniqueCFT.Report.Response
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinCorrelation axialCorrelation)
open StressTensor.Joint StressTensor.Contact
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ ρ : ℝ} {K : MixedKernel} {k m : ℕ}
    {x : Config 2 k} {y : Config 2 m} {u v : Point 2} {a : ℕ → ℝ}

theorem nearest_cons (u : Point 2) (y : Config 2 m) (t : ℝ) :
    sample (Fin.cons u y) t = Fin.cons (roundSite t u) (sample y t) := by
  funext i
  cases i using Fin.cases <;> simp [sample]

theorem pair_site (h : IsMagneticCFTLimit ν z μ W Δ) (huv : u ≠ v) :
    Tendsto (fun t => (z t : ℝ)^2 * spinCorrelation ν (roundSite t v - roundSite t u))
      (𝓝[>] 0) (𝓝 (radius (v - u) ^ (-2 * Δ))) := by
  have hr (w : Point 2) :
      Tendsto (fun t => latticePoint t (roundSite t w)) (𝓝[>] 0) (𝓝 w) :=
    sample_tendsto (x := ![w]) (p := sample ![w]) (fun _ hp => nearest _ hp) 0
  refine pair_limit h.1.1 h.2.1.nonzero h.2.2.1 (sub_ne_zero.mpr huv.symm)
    (u := fun t => roundSite t v - roundSite t u) ?_
  refine ((hr v).sub (hr u)).congr fun t => ?_
  funext i
  simp only [latticePoint, Pi.sub_apply, Int.cast_sub, mul_sub]

theorem to_reading (h : IsMagneticCFTLimit ν z μ W Δ) (hl : HasSeparatedLimit ν z ℓ K)
    (ha : IsVanishingMesh a) (h₀ : IsSeparated x y) (huv : u ≠ v)
    (h₁ : IsSeparated x (Fin.cons u (Fin.cons v y))) (A : Fin k → Tensor) :
    Tendsto (fun n =>
      latticeMoment ν z ℓ (a n) (sample x (a n))
        (Fin.cons (roundSite (a n) u) (Fin.cons (roundSite (a n) v) (sample y (a n)))) A -
      ((z (a n) : ℝ)^2 * spinCorrelation ν (roundSite (a n) v - roundSite (a n) u)) *
        latticeMoment ν z ℓ (a n) (sample x (a n)) (sample y (a n)) A)
      atTop (𝓝 (K k (m+2) x (Fin.cons u (Fin.cons v y)) A -
        radius (v - u) ^ (-2 * Δ) * K k m x y A)) := by
  have hm : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  have hleft := hl k _ x _ h₁ A (sample x) (sample _)
    (fun _ ht => ⟨nearest _ ht, nearest _ ht⟩)
  have hright := hl k m x y h₀ A (sample x) (sample y)
    (fun _ ht => ⟨nearest _ ht, nearest _ ht⟩)
  refine ((hleft.sub ((pair_site h huv).mul hright)).comp hm).congr fun n => ?_
  simp only [Function.comp_apply, nearest_cons]

/-- Boundedness is uniform over inner configurations fitting two small
boxes of the same size. The constant can depend on the outer word.
There is no sign restriction on the stress polarizations. -/
theorem connected_bound (h : IsMagneticCFTLimit ν z μ W Δ) (hl : HasSeparatedLimit ν z ℓ K)
    (hb : PredictionBound ν ℓ) (ho : Outside x y ρ) (A : Fin k → Tensor) :
    ∃ (b : ℕ) (C : ℝ), 3 ≤ b ∧ 0 < C ∧ ∀ (u v : Point 2) (d : ℝ),
      Fits u v d → (b:ℝ)*d < ρ →
      |K k (m+2) x (Fin.cons u (Fin.cons v y)) A -
        radius (v-u)^(-2*Δ) * K k m x y A| ≤ C := by
  obtain ⟨N,b,B,hN,hb',hB,hest⟩ := lattice_centered_bound ν
  obtain ⟨a,_,ha,ha₀⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hmesh : IsVanishingMesh a := ⟨ha,ha₀⟩
  have hm : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha₀, Eventually.of_forall ha⟩
  obtain ⟨D,hD,hprod⟩ := exterior_bound h hb hmesh ho.positive m A
  have hp := ho.positive
  refine ⟨b, B * ρ^(-2*Δ) * D, hb', by positivity, ?_⟩
  intro u v d hfit hd
  have hd' : 3*d < ρ := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb' : (3:ℝ) ≤ b) hfit.positive.le) hd
  have huv : u ≠ v := dist_pos.mp ((mul_pos two_pos hfit.positive).trans hfit.gap)
  have hc := to_reading h hl hmesh ho.separate huv (hfit.separated ho hd') A
  have ht := (axial_limit h.1.1 h.2.1.nonzero h.2.2.1 hp (v := fun _ => ρ)
    tendsto_const_nhds).comp hm
  apply le_of_tendsto_of_tendsto hc.abs ((ht.const_mul B).mul_const D)
  filter_upwards [hprod, ho.spaced hmesh, hfit.discrete hmesh hp hd N]
    with n hn hs ht'
  obtain ⟨hn', hbr, hu, hv, hg⟩ := ht'
  refine (hest z ℓ (a n) ρ _ hn' hbr _ _ hu hv hg _ _ A hs).trans ?_
  have hq : 0 < axialCorrelation ν ⌊ρ/a n⌋₊ := by
    rw [← arm_sq ν _]
    exact sq_pos_of_pos (arm_pos ν _)
  exact mul_le_mul_of_nonneg_left (hn _ _) (by positivity)

end StressTensor.PrimaryShift
end
