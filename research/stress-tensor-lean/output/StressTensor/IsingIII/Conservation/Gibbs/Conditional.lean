module

public import StressTensor.IsingIII.Conservation.Gibbs.Definition

/-! # Locality of the conditional average

Only the exterior observations and the finite rim of the box can enter
the average. This lets us test a conditional average against itself.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

open MeasureTheory

variable {β : ℝ} {m : ℕ} {S T : Finset Site} {F G : Reading}

theorem Reads.continuous (hf : Reads S F) : Continuous F := by
  let restrict (σ : SpinConfiguration) : ↥S → Bool := fun p => σ p.val
  let widen (η : ↥S → Bool) : SpinConfiguration := fun p =>
    if hp : p ∈ S then η ⟨p, hp⟩ else false
  have hr : Continuous restrict := continuous_pi fun p => continuous_apply p.val
  have hw : Continuous (F ∘ widen) := continuous_of_discreteTopology
  have eq : F = (F ∘ widen) ∘ restrict := by
    funext σ
    exact hf _ _ (fun p hp => by simp [widen, restrict, hp])
  rw [eq]
  exact hw.comp hr

theorem Reads.integrable (hf : Reads S F) (ν : ProbabilityMeasure SpinConfiguration) :
    Integrable F ν.toMeasure :=
  hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Reads.mul (hf : Reads S F) (hg : Reads T G) :
    Reads (S ∪ T) (fun σ => F σ * G σ) := by
  intro σ τ he
  simp only [hf σ τ (fun p hp => he p (Finset.mem_union_left _ hp)),
    hg σ τ (fun p hp => he p (Finset.mem_union_right _ hp))]

theorem Reads.sub (hf : Reads S F) (hg : Reads T G) :
    Reads (S ∪ T) (fun σ => F σ - G σ) := by
  intro σ τ he
  simp only [hf σ τ (fun p hp => he p (Finset.mem_union_left _ hp)),
    hg σ τ (fun p hp => he p (Finset.mem_union_right _ hp))]

private theorem fill_twice (m : ℕ) (σ : SpinConfiguration) (η τ : BoxConfig m) :
    fill m (fill m σ η) τ = fill m σ τ := by
  funext p
  by_cases hp : p ∈ box m <;> simp [fill, hp]

theorem Reads.exterior (hf : Reads S F) (hs : Disjoint S (box m))
    (σ : SpinConfiguration) (η : BoxConfig m) : F (fill m σ η) = F σ :=
  hf _ _ fun p hp => by simp [fill, Finset.disjoint_left.mp hs hp]

private theorem weight_reads (β : ℝ) (m : ℕ) : Reads (box (m + 2)) (blockWeight β m) := by
  intro σ τ he
  have step {p : Site} (hp : p ∈ box (m + 1)) (i : Fin 3) : p + axis i ∈ box (m + 2) := by
    apply Fintype.mem_piFinset.mpr
    intro j
    have hj := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp j)
    rw [Finset.mem_Icc, Pi.add_apply, axis, Pi.single_apply]
    split <;> constructor <;> omega
  have inner : box (m + 1) ⊆ box (m + 2) := by
    intro p hp
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
    exact Finset.mem_Icc.mpr (by constructor <;> omega)
  have hv (p : Site) (hp : p ∈ box (m + 2)) : spinValue σ p = spinValue τ p := by
    simp only [spinValue, he p hp]
  unfold blockWeight
  congr 2
  apply Finset.sum_congr rfl
  intro p hp
  rw [hv p (inner hp)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => hv _ (step hp i)

theorem Reads.conditional (hf : Reads S F) (β : ℝ) (m : ℕ) :
    Reads ((S ∪ box (m + 2)) \ box m) (conditionalAverage β m F) := by
  intro σ τ he
  have hfill (η : BoxConfig m) (p : Site) (hp : p ∈ S ∪ box (m + 2)) :
      fill m σ η p = fill m τ η p := by
    by_cases hx : p ∈ box m
    · simp [fill, hx]
    simp [fill, hx, he p (Finset.mem_sdiff.mpr ⟨hp, hx⟩)]
  have hw (η : BoxConfig m) :
      blockWeight β m (fill m σ η) = blockWeight β m (fill m τ η) :=
    weight_reads β m _ _ (fun p hp => hfill η p (Finset.mem_union_right _ hp))
  have hv (η : BoxConfig m) : F (fill m σ η) = F (fill m τ η) :=
    hf _ _ (fun p hp => hfill η p (Finset.mem_union_left _ hp))
  simp only [conditionalAverage, hv, hw]

theorem block_sum_pos (β : ℝ) (m : ℕ) (σ : SpinConfiguration) :
    0 < ∑ η : BoxConfig m, blockWeight β m (fill m σ η) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem conditionalAverage_fill (β : ℝ) (m : ℕ) (F : Reading) (σ : SpinConfiguration)
    (η : BoxConfig m) :
    conditionalAverage β m F (fill m σ η) = conditionalAverage β m F σ := by
  simp only [conditionalAverage, fill_twice]

theorem conditionalAverage_mul (hf : Reads S F) (hs : Disjoint S (box m))
    (β : ℝ) (G : Reading) (σ : SpinConfiguration) :
    conditionalAverage β m (fun τ => F τ * G τ) σ = F σ * conditionalAverage β m G σ := by
  simp only [conditionalAverage, hf.exterior hs, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem contact_iff_conditionalAverage :
    Contact β m F ↔ ∀ σ, conditionalAverage β m F σ = 0 := by
  constructor
  · intro hc σ
    rw [conditionalAverage, hc σ, zero_div]
  intro h σ
  have he := h σ
  rw [conditionalAverage, div_eq_iff (block_sum_pos β m σ).ne', zero_mul] at he
  exact he

/-- Subtracting the conditional average always leaves a contact term. -/
theorem centered_contact (β : ℝ) (m : ℕ) (F : Reading) :
    Contact β m (fun σ => F σ - conditionalAverage β m F σ) := by
  intro σ
  simp only [conditionalAverage_fill, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [conditionalAverage, div_mul_cancel₀ _ (block_sum_pos β m σ).ne', sub_self]

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
