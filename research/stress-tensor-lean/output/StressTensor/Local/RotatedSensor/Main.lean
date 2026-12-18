module

public import StressTensor.Local.RotatedSensor.Support

/-! The reflected magnetic test at the reflected center and the original
magnetic test in the rotated physical grid have the same strong limit.
The geometric reflection already acts on the centered test, so no
regularity of the microscopic choice of representatives is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedSensor

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Radial (householder householder_twice householder_orthogonal mirror mirror_motion)
open UniqueCFT.Coupling (Rigid)
open StressTensor.Affine.Rotated (coord)
open Grid (siteLift Physical)
open Grid.Rigid (turn turn_ae)
open scoped Topology

variable {M L : ℕ} {δ Δ : ℝ} {y u : Point 2} {f : RealTest}

theorem reflected (u w : Point 2) : coord (householder u) 0 w = (householder u).mulVec w := by
  have ht : (householder u).transpose = householder u := by
    simp only [householder,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.transpose_smul,Matrix.transpose_vecMulVec]
  rw [coord,sub_zero,ht]

theorem profile_eq (δ Δ : ℝ) (y u : Point 2) (f : RealTest) :
    Remote.profile δ Δ ((householder u).mulVec y) ((mirror u).pull f) =
      Remote.profile δ Δ y f ∘ coord (householder u) 0 := by
  funext w
  rw [Function.comp_apply, Remote.profile, Remote.profile, Rigid.pull_apply,mirror_motion,
    Matrix.mulVec_add, Matrix.mulVec_smul, householder_twice, reflected]

theorem profile_match
    (h : MemLp (Remote.profile δ Δ y f) 2 volume)
    (h' : MemLp (Remote.profile δ Δ ((householder u).mulVec y) ((mirror u).pull f)) 2 volume) :
    h'.toLp _ = turn (householder_orthogonal u) 0 (h.toLp _) := by
  apply Lp.ext
  refine h'.coeFn_toLp.trans (EventuallyEq.trans ?_ (turn_ae _ _ _).symm)
  rw [profile_eq]
  exact (StressTensor.Affine.Rotated.coord_preserving (householder_orthogonal u) 0).quasiMeasurePreserving.ae_eq_comp
    h.coeFn_toLp.symm

theorem matching {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {R : ℕ → ℝ} {s : ℕ → ℕ} {x x' : ℕ → Site}
    (h : IsMagneticCFTLimit ν z μ W Δ)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y))
    (hx' : Tendsto (fun n => latticePoint (R n)⁻¹ (x' n)) atTop (𝓝 ((householder u).mulVec y)))
    (hML : 2*M < L)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    (hf' : tsupport ((mirror u).pull f : Point 2 → ℝ) ⊆ {v |
      δ*((2*M:ℕ):ℝ) < ‖v-(householder u).mulVec y‖ ∧ ‖v-(householder u).mulVec y‖ < δ*L}) :
    ∃ v : Physical,
      Tendsto (fun n => siteLift (s n) (2*L)
        (Remote.sensor ν z ((mirror u).pull f) (R n) (x' n) (s n) (2*L))) atTop (𝓝 v) ∧
      Tendsto (fun n => ((turn (householder_orthogonal u) 0).comp (siteLift (s n) (4*L)))
        (Remote.sensor ν z f (R n) (x n) (s n) (4*L))) atTop (𝓝 v) := by
  have h₁ := Remote.tendsto_sensor_explicit h hR hs hratio hδ hx' (M := 2*M) (L := 2*L)
    (by omega) (enlarge hδ (by omega) hf')
  have h₂ := Remote.tendsto_sensor_explicit h hR hs hratio hδ hx (M := 2*M) (L := 4*L)
    (by omega) (enlarge hδ (by omega) hf)
  refine ⟨_,h₁,?_⟩
  rw [profile_match (Remote.profile_memLp (Δ := Δ) hδ hf)]
  exact ((turn (householder_orthogonal u) 0).continuous.tendsto _).comp h₂

end StressTensor.Local.RotatedSensor
end
