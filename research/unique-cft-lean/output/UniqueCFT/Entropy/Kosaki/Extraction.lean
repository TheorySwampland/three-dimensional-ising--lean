module

public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Sequential weak operator compactness on a separable real Hilbert
space. Extract the countable coefficient table at once, extend one
variable at a time, and apply real Riesz representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set TopologicalSpace
open scoped Topology RealInnerProductSpace

private theorem limit_from_dense {E : Type*} [MetricSpace E] {d : ℕ → E}
    (hd : DenseRange d) (f : ℕ → E → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n a b, dist (f n a) (f n b) ≤ K * dist a b)
    (h : ∀ i : ℕ, ∃ c, Tendsto (fun n => f n (d i)) atTop (𝓝 c)) (a : E) :
    ∃ c, Tendsto (fun n => f n a) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨i, hi⟩ := hd.exists_dist_lt a
    (show 0 < ε / 3 / (K + 1) by positivity)
  have he : K * dist a (d i) < ε / 3 := by
    have ht := (lt_div_iff₀' (by positivity : 0 < K + 1)).mp hi
    linarith only [ht, dist_nonneg (x := a) (y := d i)]
  obtain ⟨c, hc⟩ := h i
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  refine (dist_triangle4 (f m a) (f m (d i)) (f n (d i)) (f n a)).trans_lt ?_
  rw [dist_comm (f n (d i))]
  linarith only [hN m hm n hn, hb m a (d i), hb n a (d i), he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℕ → E →L[ℝ] E} {M : ℝ}

private theorem coefficient_bound (hb : ∀ n, ‖T n‖ ≤ M) (n : ℕ) (a b : E) :
    |⟪a, T n b⟫| ≤ ‖a‖ * (M * ‖b‖) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (((T n).le_opNorm b).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg b)))
    (norm_nonneg _))

private theorem dense_extraction (hb : ∀ n, ‖T n‖ ≤ M) (d : ℕ → E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j, ∃ c, Tendsto (fun n => ⟪d i, T (φ n) (d j)⟫) atTop (𝓝 c) := by
  let f (n : ℕ) (ij : ℕ × ℕ) := ⟪d ij.1, T n (d ij.2)⟫
  let b (ij : ℕ × ℕ) := ‖d ij.1‖ * (M * ‖d ij.2‖)
  let box := univ.pi (fun ij => Icc (-(b ij)) (b ij))
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hf (n : ℕ) : f n ∈ box := fun ij _ => abs_le.mp (coefficient_bound hb n _ _)
  obtain ⟨l, _, φ, hφ, hl⟩ := hc.tendsto_subseq hf
  exact ⟨φ, hφ, fun i j => ⟨l (i, j), tendsto_pi_nhds.mp hl (i, j)⟩⟩

private theorem coefficient_extraction [SeparableSpace E] (hb : ∀ n, ‖T n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ a b : E, ∃ c, Tendsto (fun n => ⟪a, T (φ n) b⟫) atTop (𝓝 c) := by
  let d := denseSeq E
  have hd := denseRange_denseSeq E
  obtain ⟨φ, hφ, he⟩ := dense_extraction hb d
  have hM := (norm_nonneg _).trans (hb 0)
  have h₁ (a : E) (j : ℕ) :
      ∃ c, Tendsto (fun n => ⟪a, T (φ n) (d j)⟫) atTop (𝓝 c) := by
    refine limit_from_dense hd (fun n u => ⟪u, T (φ n) (d j)⟫)
      (mul_nonneg hM (norm_nonneg (d j))) ?_ (fun i => he i j) a
    intro n u v
    rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm, mul_comm]
    exact coefficient_bound hb _ _ _
  refine ⟨φ, hφ, fun a b => ?_⟩
  refine limit_from_dense hd (fun n u => ⟪a, T (φ n) u⟫)
    (mul_nonneg (norm_nonneg a) hM) ?_ (h₁ a) b
  intro n u v
  rw [Real.dist_eq, ← inner_sub_right, ← map_sub, dist_eq_norm, mul_assoc]
  exact coefficient_bound hb _ _ _

variable [CompleteSpace E]

private theorem represent_column (hb : ∀ n, ‖T n‖ ≤ M) (b : E) (f : E → ℝ)
    (hf : ∀ a, Tendsto (fun n => ⟪a, T n b⟫) atTop (𝓝 (f a))) :
    ∃ v : E, ‖v‖ ≤ M * ‖b‖ ∧ ∀ a : E, ⟪a, v⟫ = f a := by
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun u v => tendsto_nhds_unique (hf (u + v))
        (by simpa only [inner_add_left] using (hf u).add (hf v))
      map_smul' := fun c u => tendsto_nhds_unique (hf (c • u))
        (by simpa only [real_inner_smul_left, RingHom.id_apply, smul_eq_mul] using (hf u).const_mul c) }
  have hL (a : E) : ‖L a‖ ≤ M * ‖b‖ * ‖a‖ := by
    rw [Real.norm_eq_abs, mul_comm]
    exact le_of_tendsto' (hf a).abs (fun n => coefficient_bound hb n a b)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm (L.mkContinuous _ hL), ?_, fun a => ?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact L.mkContinuous_norm_le
      (mul_nonneg ((norm_nonneg _).trans (hb 0)) (norm_nonneg b)) hL
  · rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    rfl

/-- Sequential compactness in matrix elements with preservation of the
operator norm bound. -/
theorem exists_weak_subsequence [SeparableSpace E] (hb : ∀ n, ‖T n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (x : E →L[ℝ] E), StrictMono φ ∧ ‖x‖ ≤ M ∧
      ∀ a b : E, Tendsto (fun n => ⟪a, T (φ n) b⟫) atTop (𝓝 ⟪a, x b⟫) := by
  obtain ⟨φ, hφ, he⟩ := coefficient_extraction hb
  choose f hf using he
  choose v hv hvf using fun b => represent_column (T := fun n => T (φ n))
    (fun n => hb (φ n)) b (fun a => f a b) (fun a => hf a b)
  have hlim (a b : E) : Tendsto (fun n => ⟪a, T (φ n) b⟫) atTop (𝓝 ⟪a, v b⟫) := by
    rw [hvf]
    exact hf a b
  let L : E →ₗ[ℝ] E :=
    { toFun := v
      map_add' := fun u w => ext_inner_left ℝ fun a =>
        tendsto_nhds_unique (hlim a (u + w)) (by
          simpa only [map_add, inner_add_right] using (hlim a u).add (hlim a w))
      map_smul' := fun c u => ext_inner_left ℝ fun a =>
        tendsto_nhds_unique (hlim a (c • u)) (by
          simpa only [map_smul, real_inner_smul_right, RingHom.id_apply] using
            (hlim a u).const_mul c) }
  exact ⟨φ, L.mkContinuous M hv, hφ, L.mkContinuous_norm_le ((norm_nonneg _).trans (hb 0)) hv,
    hlim⟩

end UniqueCFT.Entropy.Kosaki
end
