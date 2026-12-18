module

public import StressTensor.Separation.Fixed
public import StressTensor.Shear.Matrix.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Place one colliding pair and the remote moving point at their
specified reflected sites. The four terms use a common positive range
of physical scales and a common list of spectral levels. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x y m : Space μ}
    {l : List (Point 2)} {z : Point 2} {i j : Fin 4}

def quartet (E : MatrixElement) (g i j : Fin 4) (z w : Point 2) (t : ℝ) (u v : ℂ) : ℝ :=
  E [act g (offset z w t u),act g z,act (op g i) (offset z w t v),act (op g j) z]

def leftover (E : MatrixElement) (g i j : Fin 4) (z w : Point 2) (t : ℝ) (v : ℂ) : ℝ :=
  E [act (op g i) (offset z w t v),act (op g j) z]

theorem quartet_sum (E : MatrixElement) (i j : Fin 4) (z w : Point 2) (t : ℝ) :
    (fun u v => ∑ g, (quartet E g i j z w t u v : ℂ)) = double E i j z w t := by
  funext u v
  simp only [quartet,double,U,Complex.ofReal_sum]

theorem leftover_sum (E : MatrixElement) (i j : Fin 4) (z w : Point 2) (t : ℝ) (c : ℂ) :
    (fun v => ∑ g, c * (leftover E g i j z w t v : ℂ)) =
      fun v => c * single E (op i j) z (offset z w t v) := by
  funext v
  rw [← Finset.mul_sum,single,C,Complex.ofReal_sum]
  congr 1
  refine Fintype.sum_equiv (shift i) _ _ fun g => ?_
  rw [shift_apply,← op_assoc,op_cancel]
  rfl

theorem reflected_disjoint (hz : Chamber z) (hl : ∀ p ∈ l, Apart z p)
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (g : Fin 4) :
    act g z ∉ act (op g j) z :: l ∧ act (op g i) z ∉ act (op g j) z :: l ∧
    act g z ≠ act (op g i) z := by
  have ha (k : Fin 4) : act k z ∉ l := fun hk => (hl _ hk).left k rfl
  have hb : act (op g i) z ≠ act (op g j) z := by
    intro h
    have h₀ := hz.orbit h
    rw [op_comm g i,op_comm g j] at h₀
    exact hij ((shift g).injective h₀)
  simp only [List.mem_cons,not_or]
  exact ⟨⟨hz.image_ne hz (.inl hj) g,ha _⟩,⟨hb,ha _⟩,hz.image_ne hz (.inl hi) g⟩

theorem quartet_expansion (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (hz : Chamber z) (hl : ∀ p ∈ l, Apart z p) (hi' : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (g : Fin 4) (w : Point 2) :
    let E := fun v => Shear.Element.matrix hμ hcf.1 x y m (v ++ l)
    ∀ᶠ t : ℝ in 𝓝[>] 0, Expansion Δ (levels hμ hcf)
      (fun u v => (quartet E g i j z w t u v : ℂ))
      (fun v => normalization Δ (‖m‖^2) t * (leftover E g i j z w t v : ℂ)) := by
  intro E
  obtain ⟨h₁,h₂,h₃⟩ := reflected_disjoint hz hl hi' hj hij g
  obtain ⟨b,hb,F,hv,he⟩ := Shear.Element.triple hμ hcf hx hy hm (act (op g j) z :: l)
    (hz.act_ne_zero g) h₁ (hz.act_ne_zero (op g i)) h₂ h₃
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show 0 < b/4 by positivity))] with t ht ht'
  change 0 < t at ht
  have hb' : 4*t ≤ b := by linarith only [show t < b/4 from ht']
  have hs : ∀ᶠ v : ℂ in 𝓝 0, radius (displacement (op g i) w t v) < b := by
    simp_rw [displacement_radius _ _ ht]
    exact (continuousAt_const.mul continuousAt_id.norm).eventually_lt_const (by simpa using hb :
      t * ‖(0:ℂ)‖ < b)
  apply fixed_expansion hμ hcf hm hi g w ht hb' F
    (distant_analytic hμ hcf hm (op g i) w t b) (quartet E g i j z w t) (leftover E g i j z w t)
  · filter_upwards [hs] with v hvs
    rw [leftover,act_offset]
    exact hv _ hvs
  filter_upwards [hs] with v hvs
  intro u hu r hr hr'
  have h₄ : radius (act g (plane w u)) = ‖u‖ := by rw [Mirror.act_radius,plane_radius]
  have h₅ : 4*(t*r) ≤ b := by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) hr').trans hb'
  rw [quartet,act_offset_product,act_offset]
  exact he _ (h₄.symm ▸ hu.1) (h₄.symm ▸ hu.2) _ (mul_pos ht hr) h₅ _ hvs

theorem orbit_expansion (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (hz : Chamber z) (hl : ∀ p ∈ l, Apart z p) (hi' : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (w : Point 2) :
    let E := fun v => Shear.Element.matrix hμ hcf.1 x y m (l ++ v)
    ∀ᶠ t : ℝ in 𝓝[>] 0, Expansion Δ (levels hμ hcf) (double E i j z w t)
      (fun v => normalization Δ (‖m‖^2) t * single E (op i j) z (offset z w t v)) := by
  intro E
  have hE : (fun v => Shear.Element.matrix hμ hcf.1 x y m (v ++ l)) = E :=
    funext fun _ => Shear.Element.symmetric hμ hcf.1 x y m List.perm_append_comm
  filter_upwards [eventually_all.mpr fun g =>
    quartet_expansion hμ hcf hx hy hm hi hz hl hi' hj hij g w] with t ht
  have hh := Expansion.sum ht
  rw [quartet_sum,leftover_sum,hE] at hh
  exact hh

end StressTensor.Separation
end
