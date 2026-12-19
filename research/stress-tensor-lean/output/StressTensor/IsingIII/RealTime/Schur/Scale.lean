module

public import UniqueCFT.Entropy.Planar.CompressionPair
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Projections onto graphs with the second coordinate contracted by
a factor tending to zero. On a densely defined symmetric graph, the
projections converge strongly to the horizontal projection. This does
not use essential self-adjointness or a spectral resolution of the field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

open Filter UniqueCFT.Entropy.PulseWord.Algebra
open scoped InnerProductSpace Topology ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {G : Submodule ℂ (Double.Space E)} {x y : E}

/-- Closed symmetric operator graph in the doubled Hilbert space. -/
structure SymmetricGraph (G : Submodule ℂ (Double.Space E)) : Prop where
  closed : IsClosed (G : Set (Double.Space E))
  dense : Dense {x : E | ∃ y, Double.pair x y ∈ G}
  symmetric : ∀ {x y z w : E}, Double.pair x y ∈ G → Double.pair z w ∈ G →
    ⟪x, w⟫_ℂ = ⟪y, z⟫_ℂ

namespace SymmetricGraph

def width (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

theorem width_ne (n : ℕ) : width n ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)

theorem width_real (n : ℕ) : conj (width n) = width n := Complex.conj_ofReal _

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  unfold width
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

def stretch (c : ℂ) : Double.Space E →L[ℂ] Double.Space E :=
  (Double.put true).comp (Double.proj true) + c • (Double.put false).comp (Double.proj false)

theorem stretch_apply (c : ℂ) (z : Double.Space E) :
    stretch c z = Double.pair z.fst (c • z.snd) := by
  change Double.put true z.fst + c • Double.put false z.snd = _
  rw [← map_smul]
  exact (Double.decompose (Double.pair z.fst (c • z.snd))).symm

def scaled (G : Submodule ℂ (Double.Space E)) (n : ℕ) : Submodule ℂ (Double.Space E) :=
  G.comap (stretch (width n)⁻¹).toLinearMap

theorem scaled_iff (n : ℕ) (z : Double.Space E) :
    z ∈ scaled G n ↔ Double.pair z.fst ((width n)⁻¹ • z.snd) ∈ G := by
  change stretch (width n)⁻¹ z ∈ G ↔ _
  rw [stretch_apply]

theorem horizontal (hxy : Double.pair x y ∈ G) (n : ℕ) :
    Double.put true x + width n • Double.put false y ∈ scaled G n := by
  rw [← map_smul, show Double.put true x + Double.put false (width n • y) =
    Double.pair x (width n • y) from (Double.decompose (Double.pair x (width n • y))).symm,
    scaled_iff]
  change Double.pair x ((width n)⁻¹ • width n • y) ∈ G
  rwa [inv_smul_smul₀ (width_ne n)]

theorem put_inner (i : Bool) (x : E) (z : Double.Space E) :
    ⟪Double.put i x, z⟫_ℂ = ⟪x, Double.proj i z⟫_ℂ := by
  rw [WithLp.prod_inner_apply]
  cases i
  · change ⟪(0 : E), z.fst⟫_ℂ + ⟪x, z.snd⟫_ℂ = ⟪x, z.snd⟫_ℂ
    rw [inner_zero_left, zero_add]
  · change ⟪x, z.fst⟫_ℂ + ⟪(0 : E), z.snd⟫_ℂ = ⟪x, z.fst⟫_ℂ
    rw [inner_zero_left, add_zero]

theorem inner_put (i : Bool) (x : E) (z : Double.Space E) :
    ⟪z, Double.put i x⟫_ℂ = ⟪Double.proj i z, x⟫_ℂ := by
  rw [← inner_conj_symm, put_inner, inner_conj_symm]

variable (h : SymmetricGraph G)

include h in
theorem vertical (hxy : Double.pair x y ∈ G) (n : ℕ) :
    Double.put false x - width n • Double.put true y ∈ (scaled G n)ᗮ := by
  refine (Submodule.mem_orthogonal' _ _).mpr fun z hz => ?_
  have he := h.symmetric hxy ((scaled_iff n z).mp hz)
  rw [inner_smul_right] at he
  rw [inner_sub_left, inner_smul_left, width_real, put_inner, put_inner]
  change ⟪x, z.snd⟫_ℂ - width n * ⟪y, z.fst⟫_ℂ = 0
  rw [← he, mul_inv_cancel_left₀ (width_ne n), sub_self]

theorem scaled_closed (h : SymmetricGraph G) (n : ℕ) :
    IsClosed (scaled G n : Set (Double.Space E)) :=
  h.closed.preimage (stretch (width n)⁻¹).continuous

variable [CompleteSpace E]

def project (h : SymmetricGraph G) (n : ℕ) : Double.Space E →L[ℂ] Double.Space E := by
  let _ : CompleteSpace (scaled G n) := (h.scaled_closed n).completeSpace_coe
  exact (scaled G n).starProjection

theorem contract (n : ℕ) (z : Double.Space E) : ‖h.project n z‖ ≤ ‖z‖ := by
  let _ : CompleteSpace (scaled G n) := (h.scaled_closed n).completeSpace_coe
  exact (scaled G n).norm_starProjection_apply_le z

theorem fixed (n : ℕ) {z : Double.Space E} (hz : z ∈ scaled G n) : h.project n z = z := by
  let _ : CompleteSpace (scaled G n) := (h.scaled_closed n).completeSpace_coe
  exact Submodule.starProjection_eq_self_iff.mpr hz

theorem killed (n : ℕ) {z : Double.Space E} (hz : z ∈ (scaled G n)ᗮ) : h.project n z = 0 := by
  let _ : CompleteSpace (scaled G n) := (h.scaled_closed n).completeSpace_coe
  exact (Submodule.starProjection_apply_eq_zero_iff _).mpr hz

theorem project_horizontal (hxy : Double.pair x y ∈ G) (n : ℕ) :
    h.project n (Double.put true x) =
      Double.put true x + width n • Double.put false y - width n • h.project n (Double.put false y) := by
  have he := h.fixed n (horizontal hxy n)
  rw [map_add, map_smul] at he
  exact eq_sub_of_add_eq he

theorem project_vertical (hxy : Double.pair x y ∈ G) (n : ℕ) :
    h.project n (Double.put false x) = width n • h.project n (Double.put true y) := by
  have he := h.killed n (h.vertical hxy n)
  rw [map_sub, map_smul] at he
  exact sub_eq_zero.mp he

theorem small (z : Double.Space E) :
    Tendsto (fun n => width n • h.project n z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht := width_zero.norm.mul_const ‖z‖
  rw [norm_zero, zero_mul] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h.contract n z) (norm_nonneg _)

private theorem extend (F L : E →L[ℂ] Double.Space E)
    (he : ∀ x y, Double.pair x y ∈ G →
      Tendsto (fun n => h.project n (F x)) atTop (𝓝 (L x))) (x : E) :
    Tendsto (fun n => h.project n (F x)) atTop (𝓝 (L x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / 3 := by positivity
  have hf := Metric.tendsto_nhds.mp (F.continuous.tendsto x) _ hp
  have hl := Metric.tendsto_nhds.mp (L.continuous.tendsto x) _ hp
  obtain ⟨z, ⟨hfz, hlz⟩, y, hz⟩ := mem_closure_iff_nhds.mp (h.dense x) _ (hf.and hl)
  filter_upwards [Metric.tendsto_nhds.mp (he z y hz) _ hp] with n hn
  have hb : dist (h.project n (F x)) (h.project n (F z)) ≤ dist (F z) (F x) := by
    rw [dist_comm (F z), dist_eq_norm, dist_eq_norm, ← map_sub]
    exact h.contract _ _
  refine (dist_triangle4 _ (h.project n (F z)) (L z) _).trans_lt ?_
  linarith only [hfz, hlz, hn, hb]

theorem horizontal_limit (x : E) :
    Tendsto (fun n => h.project n (Double.put true x)) atTop (𝓝 (Double.put true x)) := by
  refine h.extend (Double.put true) (Double.put true) ?_ x
  intro u v huv
  simp_rw [h.project_horizontal huv]
  have ht := width_zero.smul_const (Double.put false v)
  rw [zero_smul] at ht
  simpa only [add_zero, sub_zero] using
    ((tendsto_const_nhds (x := Double.put true u)).add ht).sub (h.small (Double.put false v))

theorem vertical_limit (x : E) :
    Tendsto (fun n => h.project n (Double.put false x)) atTop (𝓝 0) := by
  refine h.extend (Double.put false) 0 ?_ x
  intro u v huv
  simp_rw [h.project_vertical huv]
  exact h.small _

end SymmetricGraph
end StressTensor.IsingIII.RealTime.Schur
end
