module

public import UniqueCFT.Geometry.Polygon.Frontier
import Mathlib.Data.Set.Finite.Lattice
public import UniqueCFT.Entropy.Inner.Polygon.Arc
import Mathlib.Tactic.Linarith

/-! An upper-right root has positive vertical coordinate while all
possible rounding centers lie on or below the horizontal axis. Each
other site therefore has only finitely many boundary orientations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon
open scoped RealInnerProductSpace ComplexConjugate

variable {n : ℕ} {r l θ : ℝ} {z w e d : ℂ}

private def normals (e : ℂ) (r : ℝ) : Set ℂ := {d | ‖d‖ = r ∧ ⟪d,e⟫ = 0}

private theorem finite_normals (he : e ≠ 0) (r : ℝ) : (normals e r).Finite := by
  let u := r * ‖e‖
  let T : Set ℂ := {Complex.mk 0 u, Complex.mk 0 (-u)}
  have ht : T.Finite := (finite_singleton _).insert _
  have hinj : Function.Injective (fun d => d * conj e) :=
    fun _ _ h => mul_right_cancel₀ (by simpa using he : conj e ≠ 0) h
  refine (ht.preimage hinj.injOn).subset ?_
  rintro x ⟨hx,hs⟩
  rw [real_inner_comm, Complex.inner] at hs
  have hu : ‖x * conj e‖ = u := by rw [norm_mul, Complex.norm_conj, hx]
  have hi : |(x * conj e).im| = u := by
    rw [← hu, ← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs,
      Complex.sq_norm, Complex.normSq_apply, hs, zero_mul, zero_add, sq]
  change x * conj e ∈ T
  rcases eq_or_eq_neg_of_abs_eq hi with h | h
  · exact Or.inl (Complex.ext hs h)
  · exact Or.inr (Complex.ext hs h)

private theorem edge_ne (n : ℕ) (j : Fin n) : edgeVector n j ≠ 0 := by
  intro he
  have hx := (edgeVector_re n j).symm
  have hy := (edgeVector_im n j).symm
  rw [he, Complex.zero_re] at hx
  rw [he, Complex.zero_im] at hy
  have ht := sin_sq_add_cos_sq ((j:ℝ) * turn n)
  rw [hx, hy] at ht
  norm_num at ht

private theorem finite_inner_level (hw : w ≠ 0) (hd : d ≠ 0) (z : ℂ) (t : ℝ) :
    {a : Circle | ⟪d, rotation a w + z⟫ = t}.Finite := by
  let u := conj d * Complex.I
  have hu : u ≠ 0 := mul_ne_zero (by simpa using hd : conj d ≠ 0) Complex.I_ne_zero
  refine (finite_shift_line (mul_ne_zero hw hu) (z*u) t).subset ?_
  intro a ha
  change ⟪d, rotation a w + z⟫ = t at ha
  change (rotation a (w*u) + z*u).im = t
  rw [rotation_apply, ← mul_assoc, ← add_mul, ← rotation_apply, ← ha, Complex.inner]
  unfold u
  rw [← mul_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]

private def level (A : Set ℂ) (r : ℝ) (d : ℂ) :=
  sSup ((fun x => ⟪d,x⟫) '' A) + r^2

private theorem level_eq {A : Set ℂ} {c : ℂ} (hc : c ∈ A)
    (hr : ‖z-c‖ = r) (h : ∀ w ∈ A, ⟪z-c,w-c⟫ ≤ 0) :
    ⟪z-c,z⟫ = level A r (z-c) := by
  have hm : IsGreatest ((fun x => ⟪z-c,x⟫) '' A) ⟪z-c,c⟫ := by
    refine ⟨mem_image_of_mem _ hc,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    have he := h w hw
    rw [inner_sub_right] at he
    exact sub_nonpos.mp he
  rw [level, hm.csSup_eq]
  have he := real_inner_self_eq_norm_sq (z-c)
  rw [inner_sub_right, hr] at he
  linarith only [he]

theorem finite_frontier (hn : 0 < n) (hl : 0 ≤ l) (hr : 0 < r)
    (hz : 0 < z.im) (hw : w ≠ 0) :
    {a : Circle | rotation a w + z ∈ frontier (rounded n l r)}.Finite := by
  let V (c : ℂ) := {a : Circle | ‖rotation a w + (z-c)‖ = r}
  let E (d : ℂ) := {a : Circle | ⟪d, rotation a w + z⟫ = level (core n l) r d}
  have hv : (⋃ c ∈ corners n l, V c).Finite := by
    refine (finite_corners n l).biUnion fun c hc => finite_shift_circle hw ?_ r
    have hu := support_core (show 0 ∈ Icc 0 (turn n) from ⟨le_rfl,(turn_pos hn).le⟩)
      (corners_subset n hl hc)
    simp only [support_apply, sin_zero, zero_mul, cos_zero, one_mul, zero_add] at hu
    exact sub_ne_zero.mpr fun he => hz.not_ge (he.symm ▸ hu)
  have he : (⋃ j : Fin n, ⋃ d ∈ normals (edgeVector n j) r, E d).Finite := by
    refine Set.finite_iUnion fun j => (finite_normals (edge_ne n j) r).biUnion ?_
    intro d hd
    exact finite_inner_level hw (norm_pos_iff.mp (hd.1.symm ▸ hr)) z _
  refine (hv.union he).subset ?_
  intro a ha
  obtain ⟨c,hc,hr',hm⟩ := nearest hn hl ha
  rcases corner_or_orthogonal hc hm with hv' | ⟨j,hj⟩
  · exact Or.inl (mem_iUnion₂.mpr ⟨c,hv',by
      change ‖rotation a w + (z-c)‖ = r
      rwa [← add_sub_assoc]⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion₂.mpr ⟨_,⟨hr',hj⟩,level_eq hc hr' hm⟩⟩)

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
