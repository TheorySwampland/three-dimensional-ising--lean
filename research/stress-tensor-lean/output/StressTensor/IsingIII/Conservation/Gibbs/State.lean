module

public import StressTensor.IsingIII.Conservation.Gibbs.Conditional
import StressTensor.IsingIII.Conservation.Critical.Main

/-! # Finite energy and the contact criterion

Every nonzero nonnegative local observation has strictly positive
expectation in every Gibbs state. Resampling a box containing its support
produces a strictly positive value at every exterior pattern. This turns
orthogonality to all exterior observations into pointwise contact.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

open MeasureTheory

variable {β : ℝ} {m : ℕ} {S T : Finset Site} {F G : Reading}
  {ν : ProbabilityMeasure SpinConfiguration}

/-- The free-boundary state satisfies the DLR equations on all cylinders. -/
theorem isGibbs_of_free (hν : IsFreeBoundaryState β ν) : IsGibbs β ν := by
  intro m S F hf
  have hg := hf.conditional β m
  have hc : (∫ σ, F σ - conditionalAverage β m F σ ∂ν.toMeasure) = 0 :=
    StressTensor.IsingIII.Conservation.Lattice.free_contact hν
      (hf.sub hg) (centered_contact β m F)
  rw [integral_sub (hf.integrable ν) (hg.integrable ν), sub_eq_zero] at hc
  exact hc

/-- A box containing the entire observation admits a positive summand
for every exterior pattern. -/
theorem conditionalAverage_pos (hf : Reads S F) (hs : S ⊆ box m) (hn : ∀ σ, 0 ≤ F σ)
    {τ : SpinConfiguration} (ht : 0 < F τ) (β : ℝ) (σ : SpinConfiguration) :
    0 < conditionalAverage β m F σ := by
  let η : BoxConfig m := fun p => τ p.val
  have he : F (fill m σ η) = F τ :=
    hf _ _ fun p hp => by simp [fill, hs hp, η]
  apply div_pos _ (block_sum_pos β m σ)
  apply Finset.sum_pos'
  · exact fun _ _ => mul_nonneg (hn _) (Real.exp_pos _).le
  exact ⟨η, Finset.mem_univ _, mul_pos (by rw [he]; exact ht) (Real.exp_pos _)⟩

theorem IsGibbs.integral_pos (hν : IsGibbs β ν) (hf : Reads S F) (hn : ∀ σ, 0 ≤ F σ)
    {τ : SpinConfiguration} (ht : 0 < F τ) :
    0 < ∫ σ, F σ ∂ν.toMeasure := by
  obtain ⟨r, hr⟩ := (ConstructiveQFT.Model.Ising3D.ScalingLimit.eventually_subset_box S).exists
  have hp := conditionalAverage_pos hf (m := r) hr hn ht β
  rw [hν r S F hf,
    integral_pos_iff_support_of_nonneg (fun σ => (hp σ).le) ((hf.conditional β r).integrable ν),
    Function.support_eq_univ (fun σ => (hp σ).ne'), measure_univ]
  exact zero_lt_one

/-- Every prescribed pattern on a finite set has positive probability. -/
theorem IsGibbs.pattern_pos (hν : IsGibbs β ν) (S : Finset Site) (η : ↥S → Bool) :
    0 < ν.toMeasure {σ | ∀ p : ↥S, σ p.val = η p} := by
  classical
  let I : Reading := fun σ => if ∀ p : ↥S, σ p.val = η p then 1 else 0
  have hi : Reads S I := by
    intro σ τ he
    simp only [I, he _ (Subtype.property _)]
  have hn : ∀ σ, 0 ≤ I σ := fun σ => by unfold I; split <;> simp
  let τ : SpinConfiguration := fun p => if hp : p ∈ S then η ⟨p, hp⟩ else false
  have ht : 0 < I τ := by
    have h : ∀ p : ↥S, τ p.val = η p := by intro p; simp [τ]
    unfold I
    rw [ite_eq_left h]
    exact zero_lt_one
  have he : Function.support I = {σ | ∀ p : ↥S, σ p.val = η p} := by
    ext σ
    simp [Function.mem_support, I]
  rw [← he, ← integral_pos_iff_support_of_nonneg hn (hi.integrable ν)]
  exact hν.integral_pos hi hn ht

theorem IsGibbs.average_mul (hν : IsGibbs β ν) (hf : Reads S F)
    (hg : Reads T G) (ht : Disjoint T (box m)) :
    (∫ σ, G σ * F σ ∂ν.toMeasure) =
      ∫ σ, G σ * conditionalAverage β m F σ ∂ν.toMeasure := by
  rw [hν m _ _ (hg.mul hf)]
  simp only [conditionalAverage_mul hg ht]

theorem IsGibbs.contact (hν : IsGibbs β ν) (hf : Reads S F) (hc : Contact β m F) :
    (∫ σ, F σ ∂ν.toMeasure) = 0 := by
  rw [hν m S F hf]
  simp only [contact_iff_conditionalAverage.mp hc, integral_zero]

/-- Vanishing against every finite exterior observation is equivalent to
vanishing of the conditional numerator for every exterior pattern. -/
theorem contact_iff_exterior (hν : IsGibbs β ν) (hf : Reads S F) :
    Contact β m F ↔ ∀ (T : Finset Site) (G : Reading), Disjoint T (box m) → Reads T G →
      (∫ σ, G σ * F σ ∂ν.toMeasure) = 0 := by
  constructor
  · intro hc T G ht hg
    rw [hν.average_mul hf hg ht]
    simp only [contact_iff_conditionalAverage.mp hc, mul_zero, integral_zero]
  intro hp
  apply contact_iff_conditionalAverage.mpr
  intro τ
  by_contra ht
  have hg := hf.conditional β m
  have hz := hp _ _ Finset.sdiff_disjoint hg
  rw [hν.average_mul hf hg Finset.sdiff_disjoint] at hz
  have hpos := hν.integral_pos (hg.mul hg) (fun σ => mul_self_nonneg _) (τ := τ)
    (mul_self_pos.mpr ht)
  exact hpos.ne' hz

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
