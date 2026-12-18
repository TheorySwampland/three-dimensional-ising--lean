module

public import StressTensor.Native.Fourier.Local
public import StressTensor.Native.Shape

/-! Assemble the tensor-valued exterior form using only bounded Fourier
tests. The representatives of individual components need not be chosen
linearly. All linear identities are checked on the dense probes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Fourier

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory UniqueCFT.Coupling UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {V : Set (Point 2)}
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale Submodule

abbrev UnitTest := Cylinder.Test (outside 1)

abbrev Values := Tensor → Bool → UnitTest → ℝ

def Matches (E : ExteriorForm μ) (l : Values) : Prop :=
  ∀ A b f, E.eval A (probe μ b f) = l A b f

theorem clm_ext {g h : ↥(space μ V) →L[ℝ] ℝ}
    (he : ∀ b (f : Cylinder.Test V), g (probe μ b f) = h (probe μ b f)) : g = h := by
  have hd : Dense (span ℝ (probes μ V) : Set ↥(space μ V)) := by
    intro x
    change x ∈ (span ℝ (probes μ V)).topologicalClosure
    rw [total]
    exact mem_top
  apply ContinuousLinearMap.ext_on hd
  rintro _ ⟨⟨b,f⟩,rfl⟩
  exact he b f

theorem Matches.unique {E F : ExteriorForm μ} {l : Values} (he : Matches E l) (hf : Matches F l) :
    E = F := by
  have heq : E.eval = F.eval :=
    LinearMap.ext fun A => clm_ext fun b f => (he A b f).trans (hf A b f).symm
  cases E
  cases F
  simp only [ExteriorForm.mk.injEq] at *
  exact heq

structure Linear (l : Values) : Prop where
  add : ∀ A B b f, l (A+B) b f = l A b f + l B b f
  smul : ∀ c : ℝ, ∀ A b f, l (c • A) b f = c * l A b f

theorem exists_form {l : Values} (hl : Linear l)
    (h : ∀ A, ∃ x : Ambient μ, x ∈ localSpace μ (inside 1) ∧ Represents (l A) x) :
    ∃ E : ExteriorForm μ, Matches E l := by
  choose X hin hx using h
  let B (A : Tensor) := (innerSL ℝ (X A)).comp (space μ (outside 1)).subtypeL
  have he (A b f) : B A (probe μ b f) = l A b f :=
    (real_inner_comm _ _).trans (hx A b f)
  let T : Tensor →ₗ[ℝ] (Outer μ →L[ℝ] ℝ) := {
    toFun := B
    map_add' := fun A D => clm_ext fun b f => by
      rw [he,add_apply,he,he,hl.add]
    map_smul' := fun c A => clm_ext fun b f => by
      rw [he,RingHom.id_apply,smul_apply,he,smul_eq_mul,hl.smul] }
  exact ⟨⟨T, fun A _ hz => hz (X A) (hin A)⟩, he⟩

variable {E : ExteriorForm μ} {l : Values}

theorem Matches.eval_eq (h : Matches E l) {A : Tensor} {x : Ambient μ}
    (hx : Represents (l A) x) (G : Outer μ) : E.eval A G = ⟪x,G.val⟫ := by
  have he : E.eval A = (innerSL ℝ x).comp (space μ (outside 1)).subtypeL := by
    exact clm_ext fun b f => (h A b f).trans
      ((hx b f).symm.trans (real_inner_comm _ _))
  exact DFunLike.congr_fun he G

theorem Matches.bound (h : Matches E l) {A : Tensor} {x : Ambient μ} {C : ℝ}
    (hx : Represents (l A) x) (hc : ‖x‖ ≤ C) (G : Outer μ) :
    |E.eval A G| ≤ C * ‖G‖ := by
  rw [h.eval_eq hx]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

end StressTensor.Native.Fourier
end
