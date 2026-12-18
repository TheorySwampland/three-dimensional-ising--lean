module

public import StressTensor.Separation.Angular
public import StressTensor.Separation.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! The real Taylor term of degree m on a two-plane has angular
frequencies in the closed interval from -m to m. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter Unitarity
open scoped Topology

theorem iteratedDeriv_on_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {m : ℕ}
    (hf : ContDiffAt ℝ m f 0) (x : E) :
    iteratedDeriv m (fun t : ℝ => f (t • x)) 0 =
      iteratedFDeriv ℝ m f 0 (fun _ => x) := by
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  obtain ⟨s,hs,hfs⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨u,hus,hu,hu0⟩ := mem_nhds_iff.mp hs
  have hg := hu.preimage g.continuous
  have hz : g 0 ∈ u := by simpa using hu0
  have he := g.iteratedFDerivWithin_comp_right (hfs.mono hus) hu.uniqueDiffOn
    hg.uniqueDiffOn hz (i := m) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hg (show 0 ∈ g ⁻¹' u from hz),
    iteratedFDerivWithin_of_isOpen _ hu hz, map_zero] at he
  change iteratedDeriv m (f ∘ g) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv, he]
  simp [g]

theorem frequencies_const (a : ℂ) : Frequencies 1 (fun _ => a) := by
  refine ⟨fun k => if k = 0 then a else 0, fun t => ?_⟩
  simp [ite_mul]

theorem wave_one (t : ℝ) :
    wave 1 t = Real.cos t • (1 : ℂ) + Real.sin t • Complex.I := by
  simp [wave, Complex.exp_mul_I, Complex.real_smul]

private theorem frequencies_some {m : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℂ) ℂ)
    (s : Finset (Fin m)) (z : Fin m → ℂ) :
    Frequencies (s.card + 1 : ℝ) (fun t => A (fun i => if i ∈ s then wave 1 t else z i)) := by
  induction s using Finset.induction_on generalizing z with
  | empty => simpa using frequencies_const (A z)
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    convert ((ih (Function.update z i 1)).cos_mul).add
      ((ih (Function.update z i Complex.I)).sin_mul) using 1
    funext t
    let v := fun j => if j ∈ s then wave 1 t else z j
    have hu (x : ℂ) : (fun j => if j ∈ s then wave 1 t else Function.update z i x j) =
        Function.update v i x := by
      funext j
      by_cases h : j = i
      · subst j; simp [hi]
      simp [h, v]
    have he : (fun j => if j ∈ insert i s then wave 1 t else z j) =
        Function.update v i (wave 1 t) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      simp [h,v]
    rw [he, hu, hu, wave_one, A.map_update_add, A.map_update_smul,
      A.map_update_smul, Complex.real_smul, Complex.real_smul]

theorem directional_frequencies {m : ℕ} {f : ℂ → ℂ} (hf : ContDiffAt ℝ m f 0) :
    Frequencies (m+1 : ℝ) (fun t => jet m (fun r : ℝ => f ((r : ℂ) * wave 1 t))) := by
  have h := frequencies_some (iteratedFDeriv ℝ m f 0) Finset.univ (fun _ => 0)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, ite_true] at h
  convert h.smul (m.factorial : ℂ)⁻¹ using 1
  funext t
  simp only [jet, ← Complex.real_smul, iteratedDeriv_on_line hf, div_eq_inv_mul]

end StressTensor.Separation
end
