module

public import UniqueCFT.Lattice.Report.Arc.Contact.Local
public import UniqueCFT.Lattice.Report.Null.Resampling.Nested
public import UniqueCFT.Lattice.Report.Null.Lower

/-! Exact base change of the invisible space. Projection of the
resampling sequence gives one inclusion. A lifted real invisible
reading remains a lift modulo the new maximal ideal, giving the
reverse inclusion without assuming the coefficient map is onto. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D Radial Arc
open scoped Classical TensorProduct

variable {A B E F S : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup S] [Module ℝ S]

theorem lower_range_mono (d : Differential A B)
    {σ : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] S} {τ : A ⊗[ℝ] F →ₗ[A] A ⊗[ℝ] S}
    (h : LinearMap.range σ ≤ LinearMap.range τ) :
    LinearMap.range (d.lowerMap σ) ≤ LinearMap.range (d.lowerMap τ) := by
  rintro _ ⟨x,rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    obtain ⟨v,hv⟩ := h (LinearMap.mem_range_self σ (1 ⊗ₜ[ℝ] y))
    rw [d.lowerMap_tmul,←hv,d.lower_apply]
    exact Submodule.smul_mem _ c (LinearMap.mem_range_self _ _)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] {Y : Type} [Fintype Y]

private theorem leading_coeff (c : Base B) (w : Weight) (a : Y) (q : B ⊗[ℝ] Space Y)
    {k : ℕ} {x : Local B Y} (hx : x ∈ Resampling.extended c w a q) (hk : x ∈ c.layer _ k)
    {l : B →ₗ[ℝ] ℝ} (hl : c.annihilates (k+1) l) :
    coefficient l x ∈ Resampling.kernelAt w a (Resampling.realPart c q) := by
  unfold Resampling.kernelAt
  rw [←Resampling.base_eq w c]
  exact Rapid.graded_mem (F := localRapid Y) (Resampling.project_small c w a q) hx hk hl

omit [FiniteDimensional ℝ A] in
private theorem lower_surject {N : Submodule ℝ S}
    (b : Base A) (c : Base B) (d : Differential A B)
    (M : Submodule A (A ⊗[ℝ] S)) (M' : Submodule B (B ⊗[ℝ] S))
    (σ : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] S)
    (hσ : LinearMap.range σ = M)
    (τ : A ⊗[ℝ] ↥N →ₗ[A] A ⊗[ℝ] S)
    (hτ : b.Small 1 (τ - N.subtype.baseChange A))
    (he : M = LinearMap.range τ)
    (hm : ∀ y ∈ M, d.project.toLinearMap.rTensor S y ∈ M')
    (hg : ∀ k x, x ∈ M' → x ∈ c.layer _ k →
      ∀ l, c.annihilates (k+1) l → coefficient l x ∈ N) :
    LinearMap.range (d.lowerMap σ) = M' := by
  have hh := hσ.trans he
  refine (le_antisymm (lower_range_mono d hh.le) (lower_range_mono d hh.ge)).trans ?_
  symm
  refine Base.range_lift_real (lower_small d c hτ) ?_ hg
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul u z =>
    rw [d.lowerMap_tmul]
    exact Submodule.smul_mem _ u (hm _ (he.symm ▸ LinearMap.mem_range_self τ _))
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

omit [FiniteDimensional ℝ A] in
private theorem grading_lower (b : Base A) (c : Base B) (d : Differential A B)
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) :
    ∀ k x, x ∈ Resampling.extended c w a (d.project.toLinearMap.rTensor _ q) →
      x ∈ c.layer _ k → ∀ l, c.annihilates (k+1) l →
      coefficient l x ∈ Resampling.kernelAt w a (Resampling.realPart b q) := by
  intro k x hx hk l hl
  have ht := leading_coeff c w a (d.project.toLinearMap.rTensor _ q) hx hk hl
  rwa [realPart_project b c d.project] at ht

theorem lower_invisible (b : Base A) (c : Base B) (d : Differential A B)
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (hc : Resampling.Compatible w a q)
    (σ : A ⊗[ℝ] E →ₗ[A] Local A Y)
    (hσ : LinearMap.range σ = Resampling.extended b w a q) :
    LinearMap.range (d.lowerMap σ) =
      Resampling.extended c w a (d.project.toLinearMap.rTensor _ q) := by
  let hl := Resampling.extended_lift b w a q hc
  exact lower_surject (N := Resampling.kernelAt w a (Resampling.realPart b q))
    b c d (Resampling.extended b w a q) (Resampling.extended c w a (d.project.toLinearMap.rTensor _ q))
    σ hσ hl.choose hl.choose_spec.1 hl.choose_spec.2.1
    (fun _ hy => Contact.project_extended c d hy)
    (grading_lower b c d w a q)

end UniqueCFT.Report.Null
end
