module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward

/-! Compact support and projection of test strains. All derivatives are
taken in the real Schwartz space of the magnetic field. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped ContDiff

variable {v : Fin 3 → RealTest} {H : Point 2 → Tensor}

theorem partial_apply (i : Fin 3) (f : RealTest) (x : Point 2) :
    partialTest i f x = fderiv ℝ f x (Pi.single i 1) := by
  rw [partialTest, SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]

theorem partial_compact (i : Fin 3) {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (partialTest i f : Point 2 → ℝ) := by
  rw [show (partialTest i f : Point 2 → ℝ) = _ from funext (partial_apply i f)]
  exact hf.fderiv_apply ℝ (Pi.single i 1)

theorem trace_strain (v : Fin 3 → RealTest) (x : Point 2) :
    (strain v x).trace = divergence v x := by
  rw [divergence, sum_apply]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, strain, Matrix.of_apply]
  ring

theorem strain_symm (v : Fin 3 → RealTest) (x : Point 2) : (strain v x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, strain, Matrix.of_apply, add_comm]

theorem strain_zero (v : Fin 3 → RealTest) {x : Point 2}
    (hx : x ∉ ⋃ i, tsupport (v i : Point 2 → ℝ)) : strain v x = 0 := by
  have h (i : Fin 3) : x ∉ tsupport (v i : Point 2 → ℝ) :=
    fun hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
  ext i j
  simp only [strain, Matrix.of_apply, partial_apply, fderiv_of_notMem_tsupport ℝ (h i),
    fderiv_of_notMem_tsupport ℝ (h j), zero_apply, add_zero, zero_div, Matrix.zero_apply]

theorem strain_test (hv : IsCompactFamily v) : IsTensorTest (strain v) := by
  refine ⟨?_, strain_symm v, fun i j => ?_⟩
  · have hc : IsCompact (⋃ i, tsupport (v i : Point 2 → ℝ)) := isCompact_iUnion fun i => hv i
    exact HasCompactSupport.of_support_subset_isCompact hc fun {x} hx =>
      by_contra fun h => hx (strain_zero v h)
  · exact (((partialTest i (v j)).smooth _).add
      ((partialTest j (v i)).smooth _)).div_const 2

theorem div_compact (hv : IsCompactFamily v) :
    HasCompactSupport (divergence v : Point 2 → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (strain_test hv).1
  intro x hx
  by_contra h
  exact hx (by rw [← trace_strain, image_eq_zero_of_notMem_tsupport h, Matrix.trace_zero])

/-- Pointwise traceless projection on matrix windows. -/
def project (H : Point 2 → Tensor) : Point 2 → Tensor :=
  fun x => H x - ((H x).trace / 3) • (1 : Tensor)

theorem project_trace (H : Point 2 → Tensor) (x : Point 2) : (project H x).trace = 0 := by
  simp only [project, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  norm_num

theorem project_test (hH : IsTensorTest H) : IsTensorTest (project H) := by
  refine ⟨?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact hH.1
    intro x hx
    by_contra h
    exact hx (by simp [project, image_eq_zero_of_notMem_tsupport h])
  · intro x
    show (project H x).transpose = _
    rw [project, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, (hH.2.1 x).eq]
  · intro i j
    have ht : ContDiff ℝ ∞ (fun x => (H x).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      exact ContDiff.sum fun k _ => hH.2.2 k k
    exact (hH.2.2 i j).sub ((ht.div_const 3).mul (contDiff_const (c := (1 : Tensor) i j)))

theorem project_strain (v : Fin 3 → RealTest) :
    project (strain v) = fun x => strain v x - (1 / 3 : ℝ) •
      (divergence v x • (1 : Tensor)) := by
  funext x
  rw [project, trace_strain, smul_smul]
  congr 2
  ring

end StressTensor.Ward
end
