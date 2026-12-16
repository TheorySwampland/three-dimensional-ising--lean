module

public import UniqueCFT.Analysis.Quadrature.Cube
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coordinate curves obtained by evaluating one common operator
family in local frames. The output functional and the vector may both
depend on the frame. Their norms suffice for uniform quadrature. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Set Filter Function
open scoped Topology

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {A : ℝ → H →L[ℝ] H} {B D : ℝ}

private theorem shifted_operator {g : ℝ → E} {t : ℝ} (ha : ContDiffAt ℝ 4 A 0)
    (T : H →L[ℝ] E) (w : H)
    (he : ∀ᶠ s : ℝ in 𝓝 0, g (t+s) = T (A s w)) :
    ContDiffAt ℝ 4 g t ∧ iteratedDeriv 4 g t = T (iteratedDeriv 4 A 0 w) := by
  let L : (H →L[ℝ] H) →L[ℝ] E := T.comp (ContinuousLinearMap.apply ℝ H w)
  have hsub : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun s : ℝ => s - t) by fun_prop).tendsto t
  have hg : g =ᶠ[𝓝 t] L ∘ (fun x => A (x-t)) := by
    filter_upwards [hsub.eventually he] with x hx
    change g (t+(x-t)) = _ at hx
    rw [show t+(x-t) = x by ring] at hx
    exact hx
  have hA : ContDiffAt ℝ 4 (fun x => A (x-t)) t := by
    apply ContDiffAt.comp (f := fun x => x-t)
    · simpa only [sub_self] using ha
    · fun_prop
  refine ⟨(hA.continuousLinearMap_comp L).congr_of_eventuallyEq hg,?_⟩
  rw [hg.iteratedDeriv_eq 4,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hA (by norm_num)]
  change T (iteratedDeriv 4 (fun x => A (x-t)) t w) = _
  simp only [iteratedDeriv_comp_sub_const,sub_self]

private theorem shift_update (x : Point) (i : Fin 3) (t s : ℝ) :
    update x i (t+s) = update x i t + s • Pi.single i (1:ℝ) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

theorem alongAxes_of_local
    (hp : ∀ (v : Fin 3 → ℤ) (x : Point), f (x + (fun i => (v i : ℝ))) = f x)
    (ha : ContDiffAt ℝ 4 A 0) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hl : ∀ x : Point, (∀ i, x i ∈ Icc 0 1) → ∀ i : Fin 3,
      ∃ (T : H →L[ℝ] E) (w : H), ‖T‖ ≤ B ∧ ‖w‖ ≤ D ∧
        ∀ᶠ s : ℝ in 𝓝 0, f (x + s • Pi.single i (1:ℝ)) = T (A s w)) :
    AlongAxes f (B * ‖iteratedDeriv 4 A 0‖ * D) := by
  intro x i
  let g : ℝ → E := fun t => f (update x i t)
  have he (t : ℝ) : ContDiffAt ℝ 4 g t ∧
      ‖iteratedDeriv 4 g t‖ ≤ B * ‖iteratedDeriv 4 A 0‖ * D := by
    let y := update x i t
    let a : Point := fun j => Int.fract (y j)
    let v : Fin 3 → ℤ := fun j => ⌊y j⌋
    have hy : y = a + (fun j => (v j : ℝ)) := funext fun j => (Int.fract_add_floor _).symm
    have hb : ∀ j, a j ∈ Icc (0:ℝ) 1 := fun _ => ⟨Int.fract_nonneg _,
      (Int.fract_lt_one _).le⟩
    obtain ⟨T,w,hT,hw,ht⟩ := hl a hb i
    have hg : ∀ᶠ s : ℝ in 𝓝 0, g (t+s) = T (A s w) := by
      filter_upwards [ht] with s hs
      rw [← hs]
      change f (update x i (t+s)) = _
      rw [shift_update]
      change f (y + s • Pi.single i (1:ℝ)) = _
      rw [hy,add_right_comm,hp]
    obtain ⟨hd,hd'⟩ := shifted_operator (g := g) ha T w hg
    refine ⟨hd,?_⟩
    rw [hd',mul_assoc]
    refine (T.le_of_opNorm_le hT _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    exact ((iteratedDeriv 4 A 0).le_opNorm w).trans
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  refine ⟨?_,contDiff_iff_contDiffAt.mpr fun t => (he t).1,fun t => (he t).2⟩
  intro t
  have hh : ((fun j => ((Pi.single i 1 : Fin 3 → ℤ) j : ℝ)) : Point) = Pi.single i 1 := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  have hm := hp (Pi.single i 1) (update x i t)
  rw [hh] at hm
  simpa only [shift_update,one_smul] using hm

end UniqueCFT.Rigidity.Quadrature
end
