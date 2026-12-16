module

public import UniqueCFT.Lattice.Report.Null.Order.Induction
public import UniqueCFT.Lattice.Report.Null.Order.Packet
public import UniqueCFT.Lattice.Report.Null.Order.Stationary
public import UniqueCFT.Lattice.Report.Null.Resampling.Uniform

/-! Combine the real estimates for a finite packet of orthogonal
modes with the augmentation induction. The cutoff for one packet
can increase at every step of this finite induction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open QFTModel.Ising3D Radial Resampling
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Base A} {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y}
    {H : ℝ → Type} [∀ e, AddCommGroup (H e)] [∀ e, Module ℝ (H e)]
    [∀ e, FiniteDimensional ℝ (H e)]
    (m : ∀ e, ↥(localized Y) →ₗ[ℝ] H e) (U : ∀ e, H e →ₗ[ℝ] ↥(localized Y))
    (L : ∀ e, Bundle A Y →ₗ[A] A ⊗[ℝ] H e)

set_option maxHeartbeats 750000 in
theorem packet_improves
    (hb : ∀ e, B.Small 1 (L e - (m e).baseChange A))
    (hl : let _ := localTopology Y; ∀ e, ScalarRead (L e))
    (hd : ∀ e y, m e (U e y) = y) (hu : ∀ e f, e ≠ f → ∀ y, m e (U f y) = 0)
    (w : Weight) (a : Y) (u : Space Y)
    (hp : ∀ d p : ℕ, ∃ F : Finset ℝ, (∀ e ∈ F, e ∈ Set.Icc (0:ℝ) ↑(d+p)) ∧
      ∀ f ∈ lowSpace m F, ∃ C : ℝ, 0 ≤ C ∧
        ∀ j : ℕ, (1+(j:ℝ))^d * gauge p (base w a u j f) ≤ C) :
    Improves B (fun D : ℕ => {x | ∀ e ∈ Set.Icc (0:ℝ) D, L e x = 0}) (base w a u) := by
  let _ := localTopology Y
  have : IsTopologicalAddGroup ↥(localized Y) := (local_withSeminorms Y).isTopologicalAddGroup
  have : ContinuousSMul ℝ ↥(localized Y) := (local_withSeminorms Y).continuousSMul
  intro d p
  obtain ⟨F,hF,he⟩ := hp d p
  have hclosed := lowSpace_closed m L F hb hl
  obtain ⟨t,C,hC,hh⟩ := base_uniform w a u (lowSpace m F) hclosed d p he
  refine ⟨d+p,t,C,adjust m U L F,hC,adjust_small m U L F hb,
    MatrixControl.of_rows (adjust_rows m U L F hb hl),fun x hx l => ?_⟩
  exact hh _ (adjust_mem m U L F hd hu x (fun e he => hx e (hF e he)) l)

end UniqueCFT.Report.Null.Truncation
end
