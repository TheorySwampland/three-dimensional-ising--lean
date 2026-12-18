module

public import StressTensor.Native.Cut.Operator
public import StressTensor.Kernel.Shape.Limit
public import StressTensor.Unit.Trace

/-! Only symmetric trace-free directions enter the comparison. Project
the exterior form before extracting a common subsequence. This requires
no cancellation on the scalar or antisymmetric parts of a raw source. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open StressTensor.Native.Fourier
open Matrix
open StressTensor.Unit (traceFree traceFree_one traceFree_transpose traceFree_transform)

def sym : Tensor →ₗ[ℝ] Tensor where
  toFun A := (1/2:ℝ) • (A + A.transpose)
  map_add' A B := by rw [transpose_add,add_add_add_comm A B,smul_add]
  map_smul' c A := by
    rw [RingHom.id_apply, transpose_smul, ← smul_add, smul_comm]

theorem sym_of_symm (hA : A.IsSymm) : sym A = A := by
  change (1/2:ℝ) • (A + A.transpose) = A
  rw [hA.eq, ← two_smul ℝ, smul_smul]
  norm_num

theorem sym_transpose (A : Tensor) : sym A.transpose = sym A := by
  change (1/2:ℝ) • (A.transpose + A.transpose.transpose) = (1/2:ℝ) • (A + A.transpose)
  rw [transpose_transpose,add_comm]

theorem sym_symmetric (A : Tensor) : (sym A).IsSymm := by
  change ((1/2:ℝ) • (A + A.transpose)).transpose = (1/2:ℝ) • (A + A.transpose)
  rw [transpose_smul,transpose_add,transpose_transpose,add_comm]

theorem sym_transform (Q A : Tensor) : sym (transform Q A) = transform Q (sym A) := by
  change (1/2:ℝ) • (transform Q A + (transform Q A).transpose) =
    transform Q ((1/2:ℝ) • (A + A.transpose))
  simp only [transform,transpose_mul, transpose_transpose, mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_add, add_mul]

def project : Tensor →ₗ[ℝ] Tensor := traceFree.comp sym

theorem project_apply (A : Tensor) : project A = traceFree (sym A) := rfl

theorem project_one : project 1 = 0 := by
  rw [project_apply,sym_of_symm isSymm_one,traceFree_one]

theorem project_symmetric (A : Tensor) : (project A).IsSymm := by
  change (traceFree (sym A)).transpose = _
  rw [← traceFree_transpose,(sym_symmetric A).eq]
  rfl

theorem project_trace (A : Tensor) : (project A).trace = 0 := by
  change (sym A - ((sym A).trace / 3) • (1 : Tensor)).trace = 0
  rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
  norm_num

theorem project_transform (y : Point 2) (A : Tensor) :
    project (transform (householder y) A) = transform (householder y) (project A) := by
  rw [project_apply,project_apply,sym_transform,traceFree_transform (householder_orthogonal y)]

def projected (E : ExteriorForm μ) : ExteriorForm μ where
  eval := E.eval.comp project
  localize A G h := E.localize (project A) G h

def tests (c : ℝ) (l : Values) : Values :=
  fun A => rescale c l (project A)

theorem projected_matches {E : ExteriorForm μ} {l : Values} {c : ℝ}
    (h : Matches E (rescale c l)) : Matches (projected E) (tests c l) :=
  fun A => h (project A)

def Mirrors (l : ℕ → Values) : Prop :=
  ∀ z : Site, Odd (∑ i, (z i)^2) → ∀ A : Tensor, A.IsSymm → A.trace = 0 →
    ∀ f, Tendsto (fun j => l j (transform (householder (latticePoint 1 z)) A) false f -
      l j A false (reflected (latticePoint 1 z) f)) atTop (𝓝 0)

theorem defects {E : ℕ → ExteriorForm μ} {l : ℕ → Values} {c : ℝ}
    (hE : ∀ j, Matches (E j) (rescale c (l j)))
    (he : ∀ j A f, l j A true f = 0) (hm : Mirrors l) :
    Kernel.ShapeSymmetry (fun j => tests c (l j)) := by
  constructor
  · intro A f
    simp only [tests,rescale,he,tendsto_const_nhds]
  · intro A b f
    simp only [tests,project_apply,sym_transpose,sub_self,tendsto_const_nhds]
  · intro b f
    refine tendsto_const_nhds.congr fun j => ?_
    change 0 = rescale c (l j) (project 1) b f
    rw [project_one, ← hE j, map_zero]
    rfl
  intro z hz A b f
  cases b
  · simp only [tests,rescale,project_transform, ← reflected_scaled]
    exact hm z hz (project A) (project_symmetric A) (project_trace A) (scaled c f)
  simp only [tests,rescale,he,sub_self,tendsto_const_nhds]

end StressTensor.Native.Cut
end
