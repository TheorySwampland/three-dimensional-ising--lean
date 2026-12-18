module

public import StressTensor.Experiment.Perturb.Main
public import StressTensor.Experiment.Sum
public import StressTensor.Experiment.Cover.Basic

/-! Assemble translated matrix tests using the nine symmetrized matrix
units. The input field and the crop width stay fixed in this sum. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Perturb

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (coarseSide)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {m : ℕ} {h M a : ℝ} {s : ℕ} {H : Point 2 → Tensor}
    {f : Fin m → RealTest} {d : ℝ → Point 2}

theorem shift_compact (v : Point 2) {ρ : RealTest} (hρ : HasCompactSupport ⇑ρ) :
    HasCompactSupport ⇑(shift v ρ) :=
  hρ.comp_homeomorph (Homeomorph.subRight (-v))

def component (hH : IsTensorTest H) (i : Fin 3 × Fin 3) : RealTest :=
  (Mollifier.entry_compact hH.1 i.1 i.2).toSchwartzMap (hH.2.2 i.1 i.2)

def basis (i : Fin 3 × Fin 3) : Tensor :=
  Cover.symmetrize (Matrix.single i.1 i.2 1)

theorem component_compact (hH : IsTensorTest H) (i : Fin 3 × Fin 3) :
    HasCompactSupport ⇑(component hH i) :=
  Mollifier.entry_compact hH.1 i.1 i.2

theorem translated_expansion (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (hH : IsTensorTest H) (hf : IsCompactFamily f) (s : ℕ) (M : ℝ) (ha : 0 < a)
    (v : Point 2) :
    raw ν z (fun x => H (x+v)) f s M a =
      ∑ i, raw ν z (fun x => shift v (component hH i) x • basis i) f s M a := by
  let F (i : Fin 3 × Fin 3) (x : Point 2) := shift v (component hH i) x • basis i
  have he : (fun x => H (x+v)) = ∑ i, F i := by
    funext x
    rw [Finset.sum_apply]
    simp only [F, shift_apply]
    exact Cover.expand (hH.2.1 _)
  rw [he]
  exact raw_finsetSum ν z hf s M ha Finset.univ F (fun i _ =>
    Mollifier.weight_test (Cover.symmetric _) ((shift v (component hH i)).smooth ⊤)
      (shift_compact v (component_compact hH i)))

theorem raw_tensor_shift_moving (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hA : ∀ A, Affine.MassBound ν A) (hH : IsTensorTest H)
    (hf : IsCompactFamily f) (hh : 0 < h)
    {M : ℝ → ℝ} (hM : ∀ᶠ a in 𝓝[>] (0:ℝ), 4 ≤ M a)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a =>
      raw ν z (fun x => H (x+d a)) (fun i => shift (d a) (f i))
        (coarseSide h a⁻¹) (M a) a -
      raw ν z H f (coarseSide h a⁻¹) (M a) a)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    raw_shift_moving hl (hA (basis i)) (component_compact hH i) hf hh hM hd
  rw [Finset.sum_const_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hf' : IsCompactFamily (fun i => shift (d a) (f i)) :=
    fun i => shift_compact _ (hf i)
  have he := translated_expansion ν z hH hf (coarseSide h a⁻¹) (M a) ha 0
  simp only [shift_apply, add_zero] at he
  rw [translated_expansion ν z hH hf' _ _ ha (d a), he, Finset.sum_sub_distrib]

theorem raw_tensor_shift (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hA : ∀ A, Affine.MassBound ν A) (hH : IsTensorTest H)
    (hf : IsCompactFamily f) (hh : 0 < h) (hM : 4 ≤ M)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun a =>
      raw ν z (fun x => H (x+d a)) (fun i => shift (d a) (f i)) (coarseSide h a⁻¹) M a -
      raw ν z H f (coarseSide h a⁻¹) M a) (𝓝[>] 0) (𝓝 0) :=
  raw_tensor_shift_moving hl hA hH hf hh (M := fun _ => M) (.of_forall fun _ => hM) hd

end StressTensor.Experiment.Perturb
end
