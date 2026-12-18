module

public import StressTensor.Primary.Cocycle.Reading

/-! A three-step path avoids all poles. Choose an intermediate height
outside the finite set of projections of the tail insertions. Move along
the axis to that height, translate in its orthogonal plane, and return
along the axis to the prescribed endpoint. Only endpoints are tested. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Cocycle

open Matrix QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Conservation StressTensor.TwoPoint

variable {b e : Point 2} {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {K : MixedKernel} {Δ : ℝ}

def Admissible (e b : Point 2) : Prop := (∃ s : ℝ, b = s • e) ∨ b ⬝ᵥ e = 0

private theorem fixed_polarization (hb : b ≠ 0) (he : radius e = 1) (he' : Admissible e b) :
    transform (inversionMatrix b) (vecMulVec e e) = vecMulVec e e := by
  rw [transform_dyad]
  rcases he' with ⟨s, rfl⟩ | he'
  · have hs : s ≠ 0 := by intro h; exact hb (by rw [h, zero_smul])
    have h : (inversionMatrix (s • e)).mulVec e = -e := by
      rw [reflection_scale hs, reflection_apply, ← radius_sq_eq_dotProduct, he]
      norm_num
      rw [two_smul]
      abel
    rw [h]
    ext i j
    simp [Matrix.vecMulVec_apply]
  · simp only [reflection_apply, he', mul_zero, zero_smul, sub_zero]

theorem step (hS : Similar Δ K (k+1)) (ha : Axial Δ K k)
    (h : IsSeparated (Fin.cons 0 x) y) (h' : IsSeparated (Fin.cons 0 (offset b x)) (offset b y))
    (he : radius e = 1) (he' : Admissible e b) (A : Fin k → Tensor) :
    reading Δ K (offset b x) (offset b y) A (vecMulVec e e) =
      reading Δ K x y A (vecMulVec e e) := by
  by_cases hb : b = 0
  · unfold offset
    simp [hb]
  obtain ⟨hx, hy⟩ := (offset_iff h b).mp h'
  rw [← at_head_iff hS hb h h', AtHead, fixed_polarization hb he he']
  exact ha _ _ _ (separated_chart hb h) hb (fun i => chart_ne hb (hx i))
    (fun j => chart_ne hb (hy j)) (carry b x A) e he he'

theorem path (h : IsSeparated (Fin.cons 0 x) y) (he : radius e = 1) (b : Point 2) :
    ∃ a d : Point 2,
      IsSeparated (Fin.cons 0 (offset a x)) (offset a y) ∧
      IsSeparated (Fin.cons 0 (offset d x)) (offset d y) ∧
      Admissible e a ∧ Admissible e (d - a) ∧ Admissible e (b - d) := by
  obtain ⟨t, ht⟩ := ((Set.finite_range (fun i => x i ⬝ᵥ e)).union
    (Set.finite_range (fun j => y j ⬝ᵥ e))).exists_notMem
  have good (v : Point 2) (hv : v ⬝ᵥ e = t) :
      IsSeparated (Fin.cons 0 (offset v x)) (offset v y) := by
    rw [offset_iff h v]
    exact ⟨fun i hi => ht (Or.inl ⟨i, by dsimp only; rw [hi, hv]⟩),
      fun j hj => ht (Or.inr ⟨j, by dsimp only; rw [hj, hv]⟩)⟩
  have hu : e ⬝ᵥ e = 1 := by rw [← radius_sq_eq_dotProduct, he, one_pow]
  let a := t • e
  let d := b + (t - b ⬝ᵥ e) • e
  have ha : a ⬝ᵥ e = t := by rw [show a = _ from rfl, smul_dotProduct, smul_eq_mul, hu, mul_one]
  have hd : d ⬝ᵥ e = t := by
    unfold d
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hu]
    ring
  refine ⟨a, d, good a ha, good d hd, Or.inl ⟨t, rfl⟩, Or.inr ?_, Or.inl ⟨-(t - b ⬝ᵥ e), ?_⟩⟩
  · rw [sub_dotProduct, hd, ha, sub_self]
  · rw [neg_smul]
    unfold d
    abel

theorem offset_twice (u v : Point 2) (z : Config 2 k) :
    offset (v - u) (offset u z) = offset v z := by
  funext i
  simp only [offset]
  abel

/-- Translation covariance for an arbitrary finite displacement, with
no continuity or density assumption on allowed directions. -/
theorem shift (hS : Similar Δ K (k+1)) (ha : Axial Δ K k)
    (h : IsSeparated (Fin.cons 0 x) y) (h' : IsSeparated (Fin.cons 0 (offset b x)) (offset b y))
    (he : radius e = 1) (A : Fin k → Tensor) :
    reading Δ K (offset b x) (offset b y) A (vecMulVec e e) =
      reading Δ K x y A (vecMulVec e e) := by
  obtain ⟨a, d, h₁, h₂, ha₁, ha₂, ha₃⟩ := path h he b
  have h₂' := step hS ha h₁ (by rwa [offset_twice, offset_twice]) he ha₂ A
  have h₃' := step hS ha h₂ (by rwa [offset_twice, offset_twice]) he ha₃ A
  rw [offset_twice, offset_twice] at h₂' h₃'
  exact h₃'.trans (h₂'.trans (step hS ha h h₁ he ha₁ A))

end StressTensor.Primary.Cocycle
end
