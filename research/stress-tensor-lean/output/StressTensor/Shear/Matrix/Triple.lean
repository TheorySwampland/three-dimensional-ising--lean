module

public import StressTensor.Shear.Matrix.Bilinear
public import StressTensor.Shear.Matrix.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Collision of two magnetic points in the presence of a moving third
point and arbitrarily many fixed spectators. The bilinear functional and
the two radii stay fixed through the collision. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint.Probe
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ b r s : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hs : IsScaleCovariant μ Δ} {x y m : Space μ} {l : List (Point 2)}
    {z w v u : Point 2} {F : Ambient μ}

theorem Context.remaining (h : Context hμ hs x y m l {z,w} b F)
    (hr : 0 < r) (hv : r + radius v ≤ b) :
    matrix hμ hs x y m ((w+v)::l) = ⟪point hμ hs m (w+v) r,F⟫ := by
  have hp : Placed {z,w} [w+v].toFinset b r := by
    refine ⟨hr,?_,by simp⟩
    intro q hq
    obtain rfl : q = w+v := by simpa using hq
    exact ⟨w,by simp,by rwa [add_sub_cancel_left]⟩
  simpa [L2.inner_def,Real.inner_apply,mul_comm] using h.eval _ hp

theorem Context.three (h : Context hμ hs x y m l {z,w} b F)
    (hm : Mode hs Δ m) (hzw : b+b ≤ radius (z-w))
    (hu : 0 < radius u) (hu' : radius u < 2) (hr : 0 < r) (hb : 4*r ≤ b)
    (hs' : 0 < s) (hd : s+s ≤ radius u) (hv : r*s + radius v ≤ b) :
    matrix hμ hs x y m ((z+r • u)::z::(w+v)::l) =
      ⟪packet (μ := μ) (point hμ hs m z (r*s)) (point hμ hs m (z+r • u) (r*s)),
        packet (μ := μ) F (point hμ hs m (w+v) (r*s))⟫ := by
  obtain ⟨hn,hp⟩ := (pair_placed hu hu' hr hb hs' hd z).combine hzw
    (q:=w+v) (by rwa [add_sub_cancel_left])
  let k := [w+v,z+r • u,z]
  have hk : k.toFinset = insert (w+v) [z+r • u,z].toFinset := by simp [k]
  have he := h.eval k (show Placed {z,w} k.toFinset b (r*s) by rwa [hk])
  have hperm : ((z+r • u)::z::(w+v)::l).Perm (k ++ l) :=
    (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  rw [symmetric hμ hs x y m hperm,he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packet_ae (point_bounded hμ hs hm z (r*s))
      (point hμ hs m (z+r • u) (r*s)),packet_ae h.bounded
      (point hμ hs m (w+v) (r*s))] with ω ha hb'
  rw [Real.inner_apply,ha,hb']
  rw [hk,Finset.prod_insert hn]
  simp [shifted_ne z hr hu]
  ring

theorem triple (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hm : Mode hcf.1 Δ m)
    (l : List (Point 2)) (hz : z ≠ 0) (hz' : z ∉ l) (hw : w ≠ 0) (hw' : w ∉ l)
    (hzw : z ≠ w) :
    ∃ b : ℝ, 0 < b ∧ ∃ H : Space μ →L[ℝ] Space μ →L[ℝ] ℝ,
      (∀ v : Point 2, radius v < b →
        H (vacuum μ) ((b^Δ)⁻¹ • fieldAt hμ hcf.1 Δ m (b⁻¹ • v)) =
          matrix hμ hcf.1 x y m ((w+v)::l)) ∧
      ∀ u : Point 2, 0 < radius u → radius u < 2 → ∀ r : ℝ, 0 < r → 4*r ≤ b →
        ∀ v : Point 2, radius v < b →
          r^(2*Δ) * matrix hμ hcf.1 x y m ((z+r • u)::z::(w+v)::l) =
            H (S hcf.1 (-Real.log (4*r/b)) (pair hμ hcf.1 m u))
              ((b^Δ)⁻¹ • fieldAt hμ hcf.1 Δ m (b⁻¹ • v)) := by
  obtain ⟨b,F,h,hd⟩ := reserve hμ hcf hx hy hm l hz hz' hw hw' hzw
  obtain ⟨H,hH⟩ := bilinear hμ hcf.1 h.bounded z w b
  have h₁ := h.away z (by simp)
  have h₂ := h.away w (by simp)
  refine ⟨b,h.pos,H,?_,?_⟩
  · intro v hv
    have hr := sub_pos.mpr hv
    have hs : b - radius v + radius v ≤ b := le_of_eq (sub_add_cancel _ _)
    rw [hH,← insert_second hμ hcf hm h.pos hd hr hs h.bounded h₂,
      packet_vacuum hμ hcf.1 h.bounded,h.remaining hr hs]
  intro u hu hu' r hr hb v hv
  let s := min (radius u / 4) ((b - radius v) / r)
  have hs : 0 < s := lt_min (by positivity) (div_pos (sub_pos.mpr hv) hr)
  have hs' : s+s ≤ radius u := by
    have ht : s ≤ radius u / 4 := min_le_left _ _
    linarith only [ht,hu]
  have hv' : r*s + radius v ≤ b := by
    rw [← le_sub_iff_add_le,mul_comm,← le_div_iff₀ hr]
    exact min_le_right _ _
  have hs₀ := mul_pos hr hs
  rw [h.three hm hd hu hu' hr hb hs hs' hv',hH,
    ← insert_second hμ hcf hm h.pos hd hs₀ hv' h.bounded h₂]
  simp only [← read_apply]
  exact mapped_cluster hμ hcf hm hu' hr hb hs hs'
    (opposed_packet hμ hcf m hd hs₀ hv' h.bounded h₁)

end StressTensor.Shear.Element
end
