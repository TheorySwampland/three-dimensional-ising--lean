module

public import UniqueCFT.Lattice.Report.Arc.Root
public import UniqueCFT.Lattice.Report.Null.Dense
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniqueness of a stationary real functional modulo constants.
The contraction is used only on exponentially localized readings.
Arbitrary rapidly localized readings follow by density of finite ones. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial Filter
open scoped Classical Topology TensorProduct

variable {Y : Type} {w : Weight} {R : Module.End ℝ ↥(localized Y)}

def HalfContract (w : Weight) (R : Module.End ℝ ↥(localized Y)) : Prop :=
  ∀ f : ↥(localized Y), BoxUnit w f.val → ∀ z : Site → Y,
    BoxUnit w (fun x => ((R f).val x - (R f).val z) / (1/2:ℝ))

variable {M : ↥(localized Y) →ₗ[ℝ] ℝ}
    (h : HalfContract w R) (hm : let _ := localTopology Y; Continuous M)
    (he : ∀ f, M (R f) = M f) (hz : M (one Y) = 0) (a : Y)

include h hm he hz a in
theorem stationary_unit {f : ↥(localized Y)} (hf : BoxUnit w f.val) : M f = 0 := by
  obtain ⟨p,C,hC,hc⟩ := gauge_bound_of_continuous hm
  obtain ⟨D,hD,hd⟩ := box_probes (Y := Y) w p
  have ha (k : ℕ) : ∀ g : ↥(localized Y), BoxUnit w g.val →
      |M g| ≤ (1/2:ℝ)^k * (C*D) := by
    induction k with
    | zero =>
      intro g hg
      have hb : BoxBound w 1 g.val :=
        ⟨zero_le_one,hg.size,fun m x y hxy => by rw [one_mul]; exact hg.localize m x y hxy⟩
      have hu : gauge p g ≤ D * 1 := gauge_le _ _ (by positivity) (hd hb)
      rw [mul_one] at hu
      rw [pow_zero,one_mul]
      exact (hc _).trans (mul_le_mul_of_nonneg_left hu hC)
    | succ k ih =>
      intro g hg
      let z : Site → Y := fun _ => a
      let u := (2:ℝ) • (R g - (R g).val z • one Y)
      have hu : BoxUnit w u.val := by
        have hb := h g hg z
        have ht : u.val = fun x => ((R g).val x - (R g).val z) / (1/2:ℝ) := by
          funext x
          change (2:ℝ) * ((R g).val x - (R g).val z * 1) = _
          ring
        rw [ht]
        exact hb
      have hI := ih u hu
      simp only [u,map_smul,map_sub,he,hz,mul_zero,sub_zero,smul_eq_mul,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<2)] at hI
      rw [pow_succ]
      linarith only [hI]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (C*D)
  rw [zero_mul] at ht
  exact abs_nonpos_iff.mp (ge_of_tendsto' ht fun k => ha k f hf)

include h hm he hz a in
theorem stationary_real [Fintype Y] : M = 0 := by
  let _ := localTopology Y
  apply LinearMap.ext
  intro f
  refine tendsto_nhds_unique ((hm.tendsto f).comp (boxCut_limit a f))
    ((tendsto_const_nhds (x := (0:ℝ))).congr fun k => ?_)
  let _ : Nonempty Y := ⟨a⟩
  obtain ⟨C,hC⟩ := (boxCut_reads a k f).boxBound w
  let g := boxCut a k f
  let u := C⁻¹ • g
  have hu : BoxUnit w u.val := by
    have h' : u.val = fun x => g.val x / C := by
      funext x
      change C⁻¹ * g.val x = _
      rw [div_eq_inv_mul]
    rw [h']
    exact hC.normalize
  have hx : C • u = g := by
    refine Subtype.ext (funext fun x => ?_)
    change C * (C⁻¹ * g.val x) = _
    rw [←div_eq_inv_mul]
    exact hC.scale x
  change 0 = M g
  rw [←hx,map_smul,stationary_unit h hm he hz a hu,smul_zero]

end UniqueCFT.Report.Arc
end
