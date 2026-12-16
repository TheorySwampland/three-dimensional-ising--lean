module

public import UniqueCFT.Lattice.Report.Arc.Far.UniformRead
public import UniqueCFT.Lattice.Report.Arc.Far.MeanError

/-! The scale exponent from the exterior truncation is unchanged
when the varying insertion is measured by a higher seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {I : Type*} {ℓ : Local A Y →ₗ[A] A}

theorem scaled_read (F : I → Local A Y →ₗ[ℝ] ℝ) (X R : I → ℝ)
    (hx : ∀ i, 0 < X i) (hr : ∀ i, 0 ≤ R i)
    (hc : let _ := localTopology Y; ∀ i c, Continuous
      (fun f : ↥(localized Y) => F i (c ⊗ₜ[ℝ] f)))
    (hb : ∀ f, ∃ C : ℝ, ∀ i, R i * |F i f| ≤ C * X i) :
    ∃ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ f i, R i * |F i f| ≤ C * X i * total p f := by
  let G i := (R i / X i) • F i
  have he f i : |G i f| = R i * |F i f| / X i := by
    rw [show G i f = (R i / X i) * F i f from rfl,abs_mul,
      abs_of_nonneg (div_nonneg (hr i) (hx i).le),div_mul_eq_mul_div]
  have hg : let _ := localTopology Y; ∀ i c, Continuous
      (fun f : ↥(localized Y) => G i (c ⊗ₜ[ℝ] f)) := by
    intro _ i c
    exact continuous_const.mul (hc i c)
  have hh f : ∃ C : ℝ, ∀ i, |G i f| ≤ C := by
    obtain ⟨C,hC⟩ := hb f
    exact ⟨C,fun i => by rw [he,div_le_iff₀ (hx i)]; exact hC i⟩
  obtain ⟨p,C,hC,h⟩ := uniform_read G hg hh
  refine ⟨p,C,hC,fun f i => ?_⟩
  have hu := h f i
  rwa [he,div_le_iff₀ (hx i),mul_right_comm] at hu

def insertionRead (ℓ : Local A Y →ₗ[A] A) (l : A →ₗ[ℝ] ℝ)
    (J : Local A Y) (u : Site) : Local A Y →ₗ[ℝ] ℝ :=
  l ∘ₗ ℓ.restrictScalars ℝ ∘ₗ (prod A Y J).restrictScalars ℝ ∘ₗ
    (shiftA A Y u).restrictScalars ℝ

theorem insertionRead_continuous (hℓ : MeanContinuous ℓ) (l : A →ₗ[ℝ] ℝ)
    (J : Local A Y) (u : Site) (c : A) :
    let _ := localTopology Y
    Continuous (fun f : ↥(localized Y) => insertionRead ℓ l J u (c ⊗ₜ[ℝ] f)) := by
  intro _
  have ht := (pairRead_continuous hℓ l c J).comp (difference_continuous Y u)
  have hu := (pairRead_continuous hℓ l c J)
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  refine (ht.add hu).congr fun f => ?_
  change l (ℓ (prod A Y (c ⊗ₜ[ℝ] ((shiftMap Y u) f - f)) J)) +
    l (ℓ (prod A Y (c ⊗ₜ[ℝ] f) J)) = l (ℓ (prod A Y J (shiftA A Y u (c ⊗ₜ[ℝ] f))))
  rw [shift_tmul,prod_comm J,TensorProduct.tmul_sub,map_sub,LinearMap.sub_apply,map_sub,
    map_sub,sub_add_cancel]

variable {E : ℝ → Type} [∀ d, AddCommGroup (E d)] [∀ d, Module ℝ (E d)]
    {L : ∀ d, Local A Y →ₗ[A] Mark A (E d)}
    (M : ∀ d, Mark A (E d) →ₗ[A] Local A Y)

def remainderRead (L : ∀ d, Local A Y →ₗ[A] Mark A (E d))
    (M : ∀ d, Mark A (E d) →ₗ[A] Local A Y) (s : Finset ℝ)
    (F : Local A Y →ₗ[ℝ] ℝ) : Local A Y →ₗ[ℝ] ℝ :=
  F - ∑ d ∈ s, F ∘ₗ (M d).restrictScalars ℝ ∘ₗ (L d).restrictScalars ℝ

omit [FiniteDimensional ℝ A] in
theorem remainderRead_apply (s : Finset ℝ) (F : Local A Y →ₗ[ℝ] ℝ) (V : Local A Y) :
    remainderRead L M s F V = F V - ∑ d ∈ s, F (M d (L d V)) := by
  rw [remainderRead,LinearMap.sub_apply,LinearMap.sum_apply]
  rfl

theorem remainderRead_continuous
    (hL : let _ := localTopology Y; ∀ d, ScalarRead (L d))
    (hℓ : MeanContinuous ℓ) (l : A →ₗ[ℝ] ℝ) (s : Finset ℝ) (J : Local A Y)
    (u : Site) (c : A) :
    let _ := localTopology Y
    Continuous (fun f : ↥(localized Y) =>
      remainderRead L M s (insertionRead ℓ l J u) (c ⊗ₜ[ℝ] f)) := by
  intro _
  simp only [remainderRead_apply]
  exact (insertionRead_continuous hℓ l J u c).sub (continuous_finsetSum _ fun d _ =>
    hL d c (insertionRead ℓ l J u ∘ₗ (M d).restrictScalars ℝ))

end UniqueCFT.Report.Arc.Far
end
