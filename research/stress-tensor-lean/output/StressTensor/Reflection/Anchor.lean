module

public import StressTensor.Reflection.Translate
public import StressTensor.Sampling
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Normalization

/-! At a stress pair the moving-site clause identifies the kernel at an
arbitrary translated pair with its value based at the origin. Simultaneous
rounding of both arguments need not round their difference. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ}

theorem separated_magnetic_odd (h : HasSeparatedLimit ν z ℓ K) {k m : ℕ}
    {x : Config 2 k} {y : Config 2 m} (hs : IsSeparated x y) (A : Fin k → Tensor)
    (hm : Odd m) : K k m x y A = 0 :=
  tendsto_nhds_unique
    ((h k m x y hs A (sample x) (sample y) (fun _ ha => ⟨nearest x ha, nearest y ha⟩)).congr
      fun a => lattice_moment_odd ν z ℓ a _ _ A hm)
    tendsto_const_nhds

private theorem lattice_pair_anchor (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (a : ℝ) (p : Fin 2 → Site) (A B : Tensor) :
    latticeMoment ν z ℓ a p Fin.elim0 ![A, B] =
      latticeMoment ν z ℓ a ![0, p 1 - p 0] Fin.elim0 ![A, B] := by
  have hp : (fun i => p i + -p 0) = ![0, p 1 - p 0] := by
    funext i
    fin_cases i <;> simp [sub_eq_add_neg]
  have hq : (fun i : Fin 0 => (Fin.elim0 i : Site) + -p 0) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have he := lattice_moment_translate ν z ℓ a p Fin.elim0 ![A, B] (-p 0)
  rw [hp, hq] at he
  exact he.symm

theorem stress_two_point_pair (h : HasSeparatedLimit ν z ℓ K)
    (htt : HasStressTwoPoint ν z ℓ C K) {x y : Point 2} (hxy : x ≠ y)
    {A B : Tensor} (ha : A.IsSymm) (hat : A.trace = 0) (hb : B.IsSymm) (hbt : B.trace = 0) :
    K 2 0 ![x, y] Fin.elim0 ![A, B] =
      C / radius (y - x) ^ 6 * contract A (transform (inversionMatrix (y - x)) B) := by
  have hs : IsSeparated ![x, y] (Fin.elim0 : Config 2 0) := by
    refine separated_iff.mpr ⟨?_, Function.injective_of_subsingleton _, fun _ j => Fin.elim0 j⟩
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  let p := sample ![x, y]
  have ht : ∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (![x, y] i)) :=
    sample_tendsto (x := ![x, y]) (p := p) fun _ ha => nearest _ ha
  have hd : Tendsto (fun a => latticePoint a (p a 1 - p a 0)) (𝓝[>] 0) (𝓝 (y - x)) := by
    refine ((ht 1).sub (ht 0)).congr fun a => ?_
    funext i
    simp only [latticePoint, Pi.sub_apply, Int.cast_sub, mul_sub]
  obtain ⟨he, hp⟩ := htt (y - x) (sub_ne_zero.mpr hxy.symm) A B ha hat hb hbt
  rw [← he]
  exact tendsto_nhds_unique
    ((h 2 0 ![x, y] Fin.elim0 hs ![A, B] p (fun _ => Fin.elim0)
      (fun _ h₀ => ⟨nearest _ h₀, fun i => Fin.elim0 i⟩)).congr
        fun a => lattice_pair_anchor ν z ℓ a (p a) A B)
    (hp _ hd)

end StressTensor
end
