module

public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Smear.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-! Recover an ordered Wick word by integrating its point vectors.
The Gram identity determines the two norm squares. A common
narrowing sequence determines the mixed inner product. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology InnerProductSpace

section Approximation

open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integrable_weight_smul {V : Config 2 n → E}
    (hc : ∀ x, Ordered x → ContinuousAt V x) (u : OrderedTest n) :
    Integrable (fun x => wardProduct u.f x • V x) volume := by
  have h : Continuous (fun x => wardProduct u.f x • V x) := by
    refine continuous_of_tsupport fun x hx => ?_
    exact (contDiff_wardProduct u.f).continuous.continuousAt.smul
      (hc x (ordered_of_weight u (tsupport_smul_subset_left (wardProduct u.f) V hx)))
  exact h.integrable_of_hasCompactSupport
    ((hasCompactSupport_wardProduct u.compact).smul_right (f' := V))

theorem tendsto_weight_smul [CompleteSpace E] {V : Config 2 n → E}
    (hc : ∀ x, Ordered x → ContinuousAt V x) {x : Config 2 n} (hx : Ordered x)
    {u : ℕ → OrderedTest n} (hu : Narrows x u) :
    Tendsto (fun k => ∫ y, wardProduct (u k).f y • V y) atTop (𝓝 (V x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hc x hx).preimage_mem_nhds (Metric.ball_mem_nhds (V x) (half_pos hε)))
  have hb : ∀ᶠ k in atTop, ∀ i, IsUnitBumpAt ((u k).f i) (x i) δ :=
    eventually_all.mpr fun i => hu i δ hδ
  filter_upwards [hb] with k hk
  let W := wardProduct (u k).f
  have hi : Integrable W volume :=
    (contDiff_wardProduct _).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_wardProduct (u k).compact)
  have hm : (∫ y, W y) = 1 := by
    unfold W wardProduct
    rw [integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun i _ => (hk i).mass
  have he : (∫ y, W y • V x) = V x := by rw [integral_smul_const, hm, one_smul]
  change dist (∫ y, W y • V y) (V x) < ε
  rw [dist_eq_norm, ← he,
    ← integral_sub (integrable_weight_smul hc (u k)) (hi.smul_const (V x))]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  calc
    _ ≤ ∫ y, W y * (ε / 2) := by
      refine norm_integral_le_of_norm_le (hi.mul_const (ε / 2)) (.of_forall fun y => ?_)
      change ‖W y • V y - W y • V x‖ ≤ W y * (ε / 2)
      have hn : 0 ≤ W y := by
        unfold W wardProduct
        exact Finset.prod_nonneg fun i _ => (hk i).nonneg _
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hn]
      by_cases hy : W y = 0
      · simp only [hy, zero_mul, le_refl]
      have hd : y ∈ Metric.closedBall x δ := by
        refine (dist_pi_le_iff hδ.le).mpr fun i => ?_
        unfold W wardProduct at hy
        exact (hk i).support (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i))
      have hnear : dist (V y) (V x) < ε / 2 := hs hd
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hnear.le hn
    _ = ε / 2 := by rw [integral_mul_const, hm, one_mul]

end Approximation

local notation "θ" => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {K : CorrelationKernel}

variable (h : IsMagneticCFTLimit ν z μ R Δ) (hK : RepresentsSeparatedMoments μ K)
    (V : ∀ {k : ℕ}, Config 2 k → GNS.space R)
    (hc : ∀ {k : ℕ} (x : Config 2 k), Ordered x → ContinuousAt V x)
    (hg : ∀ {k l : ℕ} (x : Config 2 k) (y : Config 2 l), Ordered x → Ordered y →
      ⟪V x, V y⟫_ℂ = (K (k + l) (Fin.append (fun i => θ (x i)) y) : ℂ))

include hK hc hg in
theorem word_inner_eq_integral_inner (u : OrderedTest n) (v : OrderedTest m) :
    ⟪(Wick.actualPair h.2.1.reconstruction).word u,
      (Wick.actualPair h.2.1.reconstruction).word v⟫_ℂ =
    ⟪∫ x, wardProduct u.f x • V x, ∫ y, wardProduct v.f y • V y⟫_ℂ := by
  have hu := integrable_weight_smul (V := @V n) hc u
  have hv := integrable_weight_smul (V := @V m) hc v
  rw [(word_inner_integral h hK u v).2, ← inner_conj_symm, ← integral_inner hu,
    ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [inner_conj_symm, ← integral_inner hv]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, Complex.real_smul, Complex.real_smul]
  by_cases hx : wardProduct u.f x = 0
  · simp [hx]
  by_cases hy : wardProduct v.f y = 0
  · simp [hy]
  rw [hg x y (ordered_of_weight u (subset_tsupport _ hx))
    (ordered_of_weight v (subset_tsupport _ hy)), mul_assoc]

include hK hc hg in
/-- The point limits and the integrated point vectors represent
the same words in the original Hilbert space. -/
theorem word_eq_integral
    (hp : ∀ {k : ℕ} (x : Config 2 k), Ordered x →
      ∃ u : ℕ → OrderedTest k, Narrows x u ∧
        Tendsto (fun j => (Wick.actualPair h.2.1.reconstruction).word (u j))
          atTop (𝓝 (V x))) (u : OrderedTest n) :
    (Wick.actualPair h.2.1.reconstruction).word u = ∫ x, wardProduct u.f x • V x := by
  let P := Wick.actualPair h.2.1.reconstruction
  let W (v : OrderedTest n) : GNS.space R := ∫ x, wardProduct v.f x • V x
  have hgram (v : OrderedTest n) : ⟪P.word u, P.word v⟫_ℂ = ⟪W u, W v⟫_ℂ :=
    word_inner_eq_integral_inner h hK V hc hg u v
  have hpoint (x : Config 2 n) (hx : Ordered x) :
      ⟪P.word u, V x⟫_ℂ = ⟪W u, V x⟫_ℂ := by
    obtain ⟨v,hv,ht⟩ := hp x hx
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_const_nhds.inner (𝕜 := ℂ) ht)
      (tendsto_const_nhds.inner (𝕜 := ℂ) (tendsto_weight_smul (V := @V n) hc hx hv))
      (.of_forall fun j => hgram (v j))
  have hm : ⟪P.word u, W u⟫_ℂ = ⟪W u, W u⟫_ℂ := by
    have hi := integrable_weight_smul (V := @V n) hc u
    unfold W
    rw [← integral_inner hi, ← integral_inner hi]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    by_cases hx : wardProduct u.f x = 0
    · simp [hx]
    rw [inner_smul_right_eq_smul, inner_smul_right_eq_smul,
      hpoint x (ordered_of_weight u (subset_tsupport _ hx))]
  have hr := congrArg (starRingEnd ℂ) hm
  simp only [inner_conj_symm] at hr
  change P.word u = W u
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simp only [inner_sub_left, inner_sub_right, hgram u, hm, hr, sub_self]

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end

#check @StressTensor.IsingIII.OPE.Buffered.Magnetic.integrable_weight_smul
#print axioms StressTensor.IsingIII.OPE.Buffered.Magnetic.integrable_weight_smul
#check @StressTensor.IsingIII.OPE.Buffered.Magnetic.tendsto_weight_smul
#print axioms StressTensor.IsingIII.OPE.Buffered.Magnetic.tendsto_weight_smul
#check @StressTensor.IsingIII.OPE.Buffered.Magnetic.word_inner_eq_integral_inner
#print axioms StressTensor.IsingIII.OPE.Buffered.Magnetic.word_inner_eq_integral_inner
#check @StressTensor.IsingIII.OPE.Buffered.Magnetic.word_eq_integral
#print axioms StressTensor.IsingIII.OPE.Buffered.Magnetic.word_eq_integral
