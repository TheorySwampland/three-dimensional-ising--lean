module

public import UniqueCFT.Geometry.Crown.Tangent
public import UniqueCFT.Entropy.TubeRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The rigid frame of a tangency point. The left frame reverses the
roles of the two wings so that no reflection invariance of the sampled
lattice is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Metric Entropy Entropy.Sweep

variable (g : Layout)

def roll (j : Bool) : Circle := ⟨⟨g.c,axis j g.s⟩,by
  change Complex.mk g.c (axis j g.s) ∈ sphere (0 : ℂ) 1
  rw [mem_sphere,dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  cases j <;> simp only [axis,Bool.false_eq_true,↓reduceIte] <;>
    linarith only [g.unit]⟩

def atEnd (j : Bool) (z : ℂ) : ℂ := rotation (g.roll j) (z - g.center j)

theorem atEnd_re (j : Bool) (z : ℂ) :
    (g.atEnd j z).re = axis j (g.along j z) := by
  rw [atEnd,rotation_apply,Complex.mul_re]
  cases j <;> simp only [roll,along,offset,Complex.sub_re,Complex.sub_im,center,axis,
    Bool.false_eq_true,↓reduceIte] <;> ring

theorem atEnd_im (j : Bool) (z : ℂ) :
    (g.atEnd j z).im = g.above j z + g.d := by
  rw [atEnd,rotation_apply,Complex.mul_im]
  cases j <;> simp only [roll,above,offset,Complex.sub_re,Complex.sub_im,center,axis,
    Bool.false_eq_true,↓reduceIte] <;> linear_combination g.d * g.unit

def sweep (j : Bool) (a b : ℝ) := g.atEnd j ⁻¹' tube g.d a b

theorem window_sweep (j : Bool) (a b : ℝ) : Window (g.sweep j a b) := by
  have h := window_tube g.d a b
  refine ⟨h.measurable.preimage ((rotation (g.roll j)).continuous.measurable.comp
    (measurable_id.sub measurable_const)),?_⟩
  obtain ⟨R,hR⟩ := h.bounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨R+‖g.center j‖,fun z hz => ?_⟩
  have he := hR (g.atEnd j z) hz
  rw [atEnd,LinearIsometryEquiv.norm_map] at he
  exact (norm_le_norm_sub_add z (g.center j)).trans (add_le_add he le_rfl)

theorem sweep_zero (j : Bool) : g.sweep j 0 0 = g.disk j := by
  ext z
  rw [sweep,mem_preimage,atEnd,tube_singleton,Complex.ofReal_zero,mem_ball,
    dist_zero_right,LinearIsometryEquiv.norm_map,disk,mem_ball,dist_eq_norm]

theorem sweep_mean {S : Finset Site → ℝ} (hs : TranslationInvariant S) (j : Bool)
    (a b : ℝ) : average S (g.sweep j a b) = average S (tube g.d a b) := by
  apply average_rigid hs (window_tube _ _ _) (g.window_sweep j a b)
    (-(rotation (g.roll j) (g.center j))) (g.roll j)
  intro z
  rw [sweep,mem_preimage,atEnd,map_sub,neg_add_eq_sub]

def left (j : Bool) := g.sweep j (-(2*g.d)) 0 \ g.disk j
def right (j : Bool) := g.sweep j 0 (2*g.d) \ g.disk j

theorem window_disk (j : Bool) : Window (g.disk j) := g.sweep_zero j ▸ g.window_sweep j 0 0

theorem window_left (j : Bool) : Window (g.left j) :=
  (g.window_sweep j _ _).sdiff (g.window_disk j)

theorem window_right (j : Bool) : Window (g.right j) :=
  (g.window_sweep j _ _).sdiff (g.window_disk j)

theorem arms_disjoint (j : Bool) : Disjoint (g.left j) (g.right j) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hl,hd⟩ ⟨hr,_⟩
  apply hd
  rw [← g.sweep_zero]
  exact ⟨hl.1,hr.2.1,hl.2.2⟩

def nearSide (i j : Bool) := if j then i else !i

theorem end_left (j : Bool) : g.endWing (nearSide false j) j ⊆ g.left j := by
  intro z hz
  obtain ⟨hx,hy,hd⟩ := end_bounds hz
  have hs := end_sign hz
  have hh := chord_pos hy
  refine ⟨?_,hd⟩
  rw [sweep,mem_preimage,mem_tube,atEnd_im,atEnd_re]
  refine ⟨hy,?_,?_⟩
  · have he : |axis j (g.along j z)| < 2*g.d := by rw [axis_abs]; exact hx
    linarith only [(abs_lt.mp he).1,hh]
  · cases j <;> simp only [nearSide,axis,Bool.false_eq_true,↓reduceIte,Bool.not_false] at hs ⊢ <;>
      linarith only [hs,hh]

theorem end_right (j : Bool) : g.endWing (nearSide true j) j ⊆ g.right j := by
  intro z hz
  obtain ⟨hx,hy,hd⟩ := end_bounds hz
  have hs := end_sign hz
  have hh := chord_pos hy
  refine ⟨?_,hd⟩
  rw [sweep,mem_preimage,mem_tube,atEnd_im,atEnd_re]
  refine ⟨hy,?_,?_⟩
  · cases j <;> simp only [nearSide,axis,Bool.false_eq_true,↓reduceIte,Bool.not_true] at hs ⊢ <;>
      linarith only [hs,hh]
  · have he : |axis j (g.along j z)| < 2*g.d := by rw [axis_abs]; exact hx
    linarith only [(abs_lt.mp he).2,hh]

end UniqueCFT.Geometry.Crown.Layout
end
