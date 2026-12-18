module

public import StressTensor.Affine.Collision.Critical
public import StressTensor.Affine.Collision.Weight

/-! Bounded versions of conditional observables on the finite record.
An atom of probability zero can be assigned the value zero. The same
version then serves all possible exterior observations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Filter MeasureTheory UniqueCFT.Entropy

private theorem atom_replacement {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    (p F : Ω → ℝ) (tag : Ω → I) {M : ℝ} (hp : ∀ ω, 0 ≤ p ω) (hM : 0 ≤ M)
    (h : ∀ i, |∑ ω ∈ Finset.univ.filter (fun ω => tag ω = i), p ω * F ω| ≤
      M * ∑ ω ∈ Finset.univ.filter (fun ω => tag ω = i), p ω) :
    ∃ A : Ω → ℝ, (∀ ω, |A ω| ≤ M) ∧ ∀ H : Ω → ℝ,
      (∀ ω τ, tag ω = tag τ → H ω = H τ) →
      ∑ ω, p ω * F ω * H ω = ∑ ω, p ω * A ω * H ω := by
  let fiber (i : I) := Finset.univ.filter (fun ω => tag ω = i)
  let a (i : I) := ∑ ω ∈ fiber i, p ω * F ω
  let b (i : I) := ∑ ω ∈ fiber i, p ω
  have hb (i : I) : 0 ≤ b i := Finset.sum_nonneg fun ω _ => hp ω
  have ha (i : I) : |a i| ≤ M * b i := h i
  have hz (i : I) (hi : b i = 0) : a i = 0 :=
    abs_nonpos_iff.mp (by simpa only [hi, mul_zero] using ha i)
  refine ⟨fun ω => a (tag ω) / b (tag ω), fun ω => ?_, fun H he => ?_⟩
  · rcases (hb (tag ω)).eq_or_lt with hi | hi
    · simpa only [← hi, div_zero, abs_zero] using hM
    rw [abs_div, abs_of_pos hi, div_le_iff₀ hi]
    exact ha _
  rw [← Finset.sum_fiberwise Finset.univ tag, ← Finset.sum_fiberwise Finset.univ tag
    (fun ω => p ω * (a (tag ω) / b (tag ω)) * H ω)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ ω ∈ fiber i, p ω * F ω * H ω) =
    ∑ ω ∈ fiber i, p ω * (a (tag ω) / b (tag ω)) * H ω
  rcases (fiber i).eq_empty_or_nonempty with hi | ⟨τ, hτ⟩
  · simp [hi]
  have ht (ω : Ω) (hw : ω ∈ fiber i) : tag ω = i := (Finset.mem_filter.mp hw).2
  have hh (ω : Ω) (hw : ω ∈ fiber i) : H ω = H τ := he _ _ ((ht ω hw).trans (ht τ hτ).symm)
  calc
    _ = ∑ ω ∈ fiber i, p ω * F ω * H τ :=
      Finset.sum_congr rfl fun ω hw => by rw [hh ω hw]
    _ = ∑ ω ∈ fiber i, p ω * (a i / b i) * H τ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      change a i * H τ = b i * (a i / b i) * H τ
      by_cases hi : b i = 0
      · simp only [hz i hi, hi, zero_mul]
      rw [mul_div_cancel₀ _ hi]
    _ = _ := Finset.sum_congr rfl fun ω hw => by rw [ht ω hw, hh ω hw]

/-- Exterior sites of the finite record, on or outside the shell. -/
def visible (D : Finset Site) (x : Site) (r : ℕ) : Finset Site :=
  (stencil D).filter fun i => r ≤ latticeRadius (i - x)

variable {D : Finset Site} {ν : CriticalState} {x : Site} {r : ℕ}
    {F : SpinConfiguration → ℝ} {M : ℝ}

def tag (D : Finset Site) (x : Site) (r : ℕ) (ω : State D) : Pattern (visible D x r) :=
  fun i => ω ⟨i.val, (Finset.mem_filter.mp i.property).1⟩

theorem tag_eq {ω τ : State D} (he : tag D x r ω = tag D x r τ)
    (i : ↥(stencil D)) (hi : r ≤ latticeRadius (i.val - x)) : ω i = τ i :=
  congrFun he ⟨i.val, Finset.mem_filter.mpr ⟨i.property, hi⟩⟩

theorem Exterior.nonneg (h : Exterior ν x r F M) : 0 ≤ M := by
  have hi := h (T := ∅) (H := fun _ => 1) (fun _ _ _ => rfl) (by simp)
  simpa using (abs_nonneg _).trans hi

theorem Exterior.replace (h : Exterior ν x r F M)
    {f : State D → ℝ} (hf : ∀ σ, f (readPattern (stencil D) σ) = F σ) :
    ∃ A : State D → ℝ, (∀ ω, |A ω| ≤ M) ∧ ∀ H : State D → ℝ,
      (∀ ω τ, tag D x r ω = tag D x r τ → H ω = H τ) →
      ∑ ω, prior ν D ω * f ω * H ω = ∑ ω, prior ν D ω * A ω * H ω := by
  apply atom_replacement _ _ (tag D x r) (prior_nonneg ν D) (Exterior.nonneg h)
  intro i
  let χ (ω : State D) : ℝ := if tag D x r ω = i then 1 else 0
  have hc : SpinLocal (visible D x r) (fun σ => χ (readPattern (stencil D) σ)) := by
    intro σ τ he
    have eq : tag D x r (readPattern (stencil D) σ) = tag D x r (readPattern (stencil D) τ) :=
      funext fun j => he _ j.property
    simp only [χ, eq]
  have hh := h hc (fun _ hi => (Finset.mem_filter.mp hi).2)
  have h₁ : (∫ σ, F σ * χ (readPattern (stencil D) σ) ∂ν.val.toMeasure) =
      ∑ ω, prior ν D ω * (f ω * χ ω) := by
    simp_rw [← hf]
    exact integral_state ν D (fun ω => f ω * χ ω)
  have h₂ : (∫ σ, |χ (readPattern (stencil D) σ)| ∂ν.val.toMeasure) =
      ∑ ω, prior ν D ω * |χ ω| := integral_state ν D (fun ω => |χ ω|)
  rw [h₁, h₂] at hh
  simpa only [χ, Finset.sum_filter, abs_ite, abs_one, abs_zero, mul_ite, mul_one, mul_zero] using hh

end StressTensor.Affine.Collision
end
