module

public import UniqueCFT.Analysis.SecondDifferenceLaplacian
public import UniqueCFT.Analysis.SecondDifferenceMixed

/-! Mixed centered Laplacians on a pair of three-dimensional points. Both
steps can tend to zero independently. Harmonicity in the first argument
near the second point makes the mixed limit vanish. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter QFTInfra.Foundation
open scoped Topology ContDiff

private abbrev axis (i : Fin 3) : Point 2 := Pi.single i 1

private theorem secondDifference_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (h : ℝ) (v : E) (f : ι → E → ℝ) (x : E) :
    secondDifference h v (fun y => ∑ i, f i y) x = ∑ i, secondDifference h v (f i) x := by
  simp only [secondDifference, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_div]

private theorem secondDifference_fst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E × F → ℝ) (x : E) (y : F) (v : E) (h : ℝ) :
    secondDifference h (v, (0 : F)) G (x, y) =
      secondDifference h v (fun u => G (u, y)) x := by
  simp [secondDifference, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk]

private theorem secondDifference_snd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E × F → ℝ) (x : E) (y : F) (w : F) (k : ℝ) :
    secondDifference k ((0 : E), w) G (x, y) =
      secondDifference k w (fun z => G (x, z)) y := by
  simp [secondDifference, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk]

variable {H : Point 2 → Point 2 → ℝ} {x y : Point 2}

private theorem laplacian3_fst (hf : ContDiffAt ℝ 2 (Function.uncurry H) (x, y)) :
    laplacian3 (fun u => H u y) x =
      ∑ i : Fin 3, directionalSecond (axis i, 0) (Function.uncurry H) (x, y) := by
  have hu : ContDiffAt ℝ 2 (fun u => H u y) x :=
    hf.comp x (contDiffAt_id.prodMk contDiffAt_const)
  apply tendsto_nhds_unique (tendsto_diffLaplacian_of_two hu)
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_secondDifference hf (axis i, 0)
  apply Tendsto.congr _ ht
  intro h
  exact Finset.sum_congr rfl fun i _ => secondDifference_fst (Function.uncurry H) x y (axis i) h

private theorem laplacian3_mixed (hf : ContDiffAt ℝ 4 (Function.uncurry H) (x, y)) :
    laplacian3 (fun z => laplacian3 (fun u => H u z) x) y =
      ∑ j : Fin 3, ∑ i : Fin 3,
        directionalSecond (0, axis j)
          (directionalSecond (axis i, 0) (Function.uncurry H)) (x, y) := by
  have hd (i) : ContDiffAt ℝ 2 (directionalSecond (axis i, 0) (Function.uncurry H)) (x, y) :=
    contDiffAt_directionalSecond (n := 2) (by convert hf using 1; norm_num) _
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    tendsto_finsetSum Finset.univ fun i _ => tendsto_secondDifference (hd i) (0, axis j)
  have he : (fun z => laplacian3 (fun u => H u z) x) =ᶠ[𝓝 y]
      (fun z => ∑ i : Fin 3, directionalSecond (axis i, 0) (Function.uncurry H) (x, z)) := by
    have hu : Tendsto (fun z => (x, z)) (𝓝 y) (𝓝 (x, y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hu.eventually (hf.eventually (by simp))] with z hz
    exact laplacian3_fst (hz.of_le (by norm_num))
  rw [laplacian3_congr he]
  have htrace : ContDiffAt ℝ 2 (fun z => ∑ i : Fin 3,
      directionalSecond (axis i, 0) (Function.uncurry H) (x, z)) y :=
    ContDiffAt.sum fun i _ => (hd i).comp y (contDiffAt_const.prodMk contDiffAt_id)
  apply tendsto_nhds_unique (tendsto_diffLaplacian_of_two htrace)
  apply Tendsto.congr _ ht
  intro k
  apply Finset.sum_congr rfl
  intro j _
  change _ = secondDifference k (axis j) (fun z => ∑ i : Fin 3,
    directionalSecond (axis i, 0) (Function.uncurry H) (x, z)) y
  rw [secondDifference_sum]
  exact Finset.sum_congr rfl fun i _ => secondDifference_snd _ _ _ _ _

/-- Joint convergence of the two discrete Laplacians, with no restriction
on the ratio of their steps. -/
theorem tendsto_diffLaplacian_pair
    (hs : ContDiffAt ℝ 4 (Function.uncurry H) (x, y)) :
    Tendsto (fun a : ℝ × ℝ => diffLaplacian a.1 (fun u => diffLaplacian a.2 (H u) y) x)
      ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (laplacian3 (fun z => laplacian3 (fun u => H u z) x) y)) := by
  rw [laplacian3_mixed hs, Finset.sum_comm]
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_mixed_secondDifference hs (axis i, 0) (0, axis j)
  apply Tendsto.congr _ ht
  intro a
  apply Finset.sum_congr rfl
  intro i _
  change _ = secondDifference a.1 (axis i) (fun u =>
    ∑ j : Fin 3, secondDifference a.2 (axis j) (H u) y) x
  rw [secondDifference_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [secondDifference_fst]
  simp only [secondDifference_snd, Function.uncurry_apply_pair]

/-- Harmonicity of the first variable, evaluated at x for all second points
near y, annihilates the diagonal double-difference limit. -/
theorem tendsto_diffLaplacian_kernel (hs : ContDiffAt ℝ ∞ (Function.uncurry H) (x, y))
    (hh : ∀ᶠ v in 𝓝 y, laplacian3 (fun u => H u v) x = 0) :
    Tendsto (fun h => diffLaplacian h (fun u => diffLaplacian h (H u) y) x)
      (𝓝[>] 0) (𝓝 0) := by
  have he := laplacian3_congr (x := y) (u := fun z => laplacian3 (fun u => H u z) x)
    (v := fun _ => 0) hh
  have hz : laplacian3 (fun _ => 0) y = 0 := by simp [laplacian3]
  have ht := tendsto_diffLaplacian_pair (H := H) (x := x) (y := y) (hs.of_le (by simp))
  rw [he, hz] at ht
  have hdiag : Tendsto (fun h : ℝ => (h, h)) (𝓝[>] 0) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) :=
    tendsto_id.prodMk tendsto_id
  have hd := ht.comp hdiag
  simpa only [Function.comp_def] using hd

end UniqueCFT
end
