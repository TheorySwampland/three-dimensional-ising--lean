module

public import StressTensor.IsingIII.TTT.BasisKernel.Realization

/-! The vector space of separated restrictions is linearly equivalent
to two real readings. Restricting the domain removes arbitrary collision
values before comparing kernels. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

/-- Matrix tests on injective triples only. -/
abbrev SeparatedReading := {x : Config 2 3 // Function.Injective x} → (Fin 3 → Tensor) → ℝ

def restriction (K : Kernel) : SeparatedReading := fun x A => K x.val A

theorem kernel_linear (p q : ℝ) (x : Config 2 3) (hx : Function.Injective x)
    (A : Fin 3 → Tensor) :
    kernel p q x A = p * kernel 1 0 x A + q * kernel 0 1 x A := by
  obtain ⟨a, b, he⟩ := reconstruction x hx A
  have hv (r s : ℝ) : kernel r s x A = a * r + b * s := by
    rw [he _ (admissible r s), (readings r s).1, (readings r s).2]
  rw [hv, hv, hv]
  ring

/-- A linear section of the two readings on separated configurations. -/
def synthesize : (ℝ × ℝ) →ₗ[ℝ] SeparatedReading where
  toFun d := restriction (kernel d.1 d.2)
  map_add' d e := by
    funext x A
    simp only [restriction, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    rw [kernel_linear _ _ _ x.property, kernel_linear d.1 d.2 _ x.property,
      kernel_linear e.1 e.2 _ x.property]
    ring
  map_smul' c d := by
    funext x A
    simp only [restriction, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      RingHom.id_apply, smul_eq_mul]
    rw [kernel_linear _ _ _ x.property, kernel_linear d.1 d.2 _ x.property]
    ring

def read (F : SeparatedReading) : ℝ × ℝ :=
  (8 * (4 * Real.pi) ^ 3 * F ⟨_, pole_triple⟩ ![longitudinal, longitudinal, longitudinal],
    8 * (4 * Real.pi) ^ 3 * F ⟨_, pole_triple⟩ ![transverse, longitudinal, transverse])

theorem read_synthesize : Function.LeftInverse read synthesize :=
  fun d => Prod.ext (readings d.1 d.2).1 (readings d.1 d.2).2

/-- The subspace singled out by the admissibility laws. -/
def space : Submodule ℝ SeparatedReading := synthesize.range

theorem mem_space_iff (F : SeparatedReading) :
    F ∈ space ↔ ∃ K : Kernel, IsAdmissible K ∧ restriction K = F := by
  rw [space, LinearMap.mem_range]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨kernel d.1 d.2, admissible _ _, rfl⟩
  · rintro ⟨K, hK, rfl⟩
    let p := axial K longitudinal longitudinal longitudinal
    let q := axial K transverse longitudinal transverse
    refine ⟨(p, q), ?_⟩
    funext x A
    exact determined (admissible p q) hK (readings p q).1 (readings p q).2 x.val x.property A

/-- The inverse reads the normalized NNN and WNW values. -/
def readingEquiv : (ℝ × ℝ) ≃ₗ[ℝ] space :=
  LinearEquiv.ofInjective synthesize read_synthesize.injective

theorem readingEquiv_apply (p q : ℝ) :
    (readingEquiv (p, q)).val = restriction (kernel p q) := rfl

theorem readingEquiv_symm (F : space) : readingEquiv.symm F = read F.val := by
  obtain ⟨d, rfl⟩ := readingEquiv.surjective F
  rw [LinearEquiv.symm_apply_apply]
  exact (read_synthesize d).symm

theorem dimension : Module.finrank ℝ space = 2 := by
  rw [← readingEquiv.finrank_eq, Module.finrank_prod, Module.finrank_self]

end StressTensor.IsingIII.TTT.BasisKernel
end
