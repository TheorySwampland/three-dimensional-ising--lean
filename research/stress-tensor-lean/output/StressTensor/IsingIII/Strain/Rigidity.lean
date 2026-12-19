module

public import StressTensor.IsingIII.Strain.Basic
import StressTensor.Lower.Velocity
import UniqueCFT.Conformal.Radial.Cubic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! A compactly supported velocity with zero traceless directional strain
is zero. The diagonal derivatives agree, and their common value has
opposite second derivatives along every two distinct coordinate axes. -/

@[expose] public section
namespace StressTensor.IsingIII.Strain

open QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (axis radius_axis dot_axis axis_self axis_other)

variable {v : Fin 3 → RealTest}

/-- A compactly supported test constant on each line of one coordinate
direction is zero, since every such line leaves the support. -/
private theorem zero_of_partial {f : RealTest} (hf : HasCompactSupport (f : Point 2 → ℝ))
    (i : Fin 3) (hi : partialTest i f = 0) : f = 0 := by
  obtain ⟨B,hB⟩ := hf.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  apply SchwartzMap.ext
  intro x
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ => f (x + t • axis i)) 0 s := by
    have hp : HasDerivAt (fun t : ℝ => x + t • axis i) (axis i) s := by
      simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (axis i)).const_add x
    have ht := (f.differentiable _).hasFDerivAt.comp_hasDerivAt s hp
    have he : fderiv ℝ f (x + s • axis i) (axis i) = 0 := by
      rw [axis, ← Ward.partial_apply, hi, zero_apply]
    rw [he] at ht
    exact ht
  let t := B + 1 - x i
  have hx : x + t • axis i ∉ tsupport (f : Point 2 → ℝ) := by
    intro h
    have hl := (norm_le_pi_norm (x + t • axis i) i).trans (hB _ h)
    rw [Real.norm_eq_abs, Pi.add_apply, Pi.smul_apply, axis_self, smul_eq_mul, mul_one] at hl
    have hu := (le_abs_self _).trans hl
    unfold t at hu
    linarith
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 0 t
  simpa only [zero_smul, add_zero, image_eq_zero_of_notMem_tsupport hx, zero_apply] using he

private theorem axis_entry (v : Fin 3 → RealTest) (x : Point 2) (i j : Fin 3) :
    fderiv ℝ (velocity v) x (axis j) i = partialTest j (v i) x := by
  have hd := fderiv_pi (φ := fun k => (v k : Point 2 → ℝ)) (fun k => (v k).differentiable x)
  unfold velocity
  rw [hd, Ward.partial_apply]
  rfl

private theorem diagonal (hz : ∀ x e, radius e = 1 → slope v x e = 0)
    (i : Fin 3) (x : Point 2) : partialTest i (v i) x = divergence v x / 3 := by
  have he := hz x (axis i) (radius_axis i)
  rwa [slope, dot_axis, axis_entry, sub_eq_zero] at he

/-- A rational unit vector in each coordinate plane detects the
off-diagonal symmetric part once the diagonal entries are known. -/
private theorem skew (hz : ∀ x e, radius e = 1 → slope v x e = 0)
    (i j : Fin 3) (hij : i ≠ j) : partialTest j (v i) = -partialTest i (v j) := by
  let e := (3/5 : ℝ) • axis i + (4/5 : ℝ) • axis j
  have he : radius e = 1 := by
    apply (sq_eq_sq₀ (show 0 ≤ radius e from Real.sqrt_nonneg _) zero_le_one).mp
    rw [UniqueCFT.radius_sq_eq_dotProduct]
    norm_num [e, dotProduct_add, dotProduct_smul, dot_axis, axis_other hij, axis_other hij.symm]
  apply SchwartzMap.ext
  intro x
  have h := hz x e he
  simp only [slope, e, dotProduct_add, dotProduct_smul, dot_axis, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, axis_entry, diagonal hz] at h
  rw [neg_apply]
  linarith only [h]

private theorem second_opposite {d : RealTest} (hd : ∀ i, partialTest i (v i) = d)
    (hz : ∀ x e, radius e = 1 → slope v x e = 0)
    (i j : Fin 3) (hij : i ≠ j) :
    partialTest j (partialTest j d) = -partialTest i (partialTest i d) := by
  have comm (l n : Fin 3) (f : RealTest) :
      partialTest l (partialTest n f) = partialTest n (partialTest l f) :=
    SchwartzMap.ext fun x => Lower.partial_commute f x l n
  have neg (l : Fin 3) (f : RealTest) : partialTest l (-f) = -partialTest l f := by
    simp only [partialTest, map_neg]
  calc
    _ = partialTest j (partialTest i (partialTest j (v i))) := by
      rw [← hd i, comm j i (v i)]
    _ = -partialTest j (partialTest i (partialTest i (v j))) := by
      rw [skew hz i j hij, neg, neg]
    _ = -partialTest i (partialTest i d) := by
      rw [comm j i (partialTest i (v j)), comm j i (v j), hd j]

/-- A nonzero compactly supported velocity has a nonzero directional
strain somewhere. Three coordinate directions force the common diagonal
derivative of a hypothetical solution to vanish. -/
theorem exists_slope (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ∃ x e : Point 2, radius e = 1 ∧ slope v x e ≠ 0 := by
  by_contra h
  have hz (x e : Point 2) (he : radius e = 1) : slope v x e = 0 :=
    by_contra fun hne => h ⟨x,e,he,hne⟩
  let d := partialTest 0 (v 0)
  have hd (i : Fin 3) : partialTest i (v i) = d :=
    SchwartzMap.ext fun x => (diagonal hz i x).trans (diagonal hz 0 x).symm
  have hc : HasCompactSupport (d : Point 2 → ℝ) := Ward.partial_compact 0 (hv 0)
  have hzero : d = 0 := by
    apply zero_of_partial hc 0
    apply zero_of_partial (Ward.partial_compact 0 hc) 0
    apply SchwartzMap.ext
    intro x
    have hs (i j : Fin 3) (hij : i ≠ j) :
        partialTest j (partialTest j d) x = -partialTest i (partialTest i d) x := by
      rw [second_opposite hd hz i j hij, neg_apply]
    rw [zero_apply]
    linarith only [hs 0 1 (by decide), hs 1 2 (by decide), hs 2 0 (by decide)]
  exact hn (funext fun i => zero_of_partial (hv i) i ((hd i).trans hzero))

end StressTensor.IsingIII.Strain
