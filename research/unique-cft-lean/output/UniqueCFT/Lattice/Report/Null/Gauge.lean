module

public import UniqueCFT.Lattice.Report.Null.Complete
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! Seminorms for rapid dependence on the observed letters. The
zeroth-order test includes the uniform bound of the reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D
open scoped Classical

variable {Y : Type} (p : ℕ) (f : ↥(localized Y))

def probeSize := ⨆ z : Probe Y, z.weight^p * |z.read f.val|

theorem probeSize_bound (z : Probe Y) : z.weight^p * |z.read f.val| ≤ probeSize p f := by
  obtain ⟨C,_,hc⟩ := f.property p
  exact le_ciSup (show BddAbove (Set.range (fun t : Probe Y =>
    t.weight^p * |t.read f.val|)) from ⟨C,by rintro _ ⟨t,rfl⟩; exact hc t⟩) z

theorem probeSize_nonneg : 0 ≤ probeSize p f :=
  Real.iSup_nonneg fun z => mul_nonneg (pow_nonneg z.positive.le _) (abs_nonneg _)

theorem probeSize_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : Probe Y, z.weight^p * |z.read f.val| ≤ C) : probeSize p f ≤ C := by
  rcases isEmpty_or_nonempty (Probe Y) with he|he
  · rw [probeSize,Real.iSup_of_isEmpty]
    exact hC
  exact ciSup_le h

def gauge : Seminorm ℝ ↥(localized Y) :=
  Seminorm.ofSMulLE (probeSize p)
    (le_antisymm (probeSize_le _ _ le_rfl fun _ => by simp) (probeSize_nonneg _ _))
    (fun u v => by
      refine probeSize_le _ _ (add_nonneg (probeSize_nonneg _ _) (probeSize_nonneg _ _)) fun z => ?_
      rw [Submodule.coe_add,map_add]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg z.positive.le _)).trans ?_
      rw [mul_add]
      exact add_le_add (probeSize_bound _ _ z) (probeSize_bound _ _ z))
    (fun c u => by
      refine probeSize_le _ _ (mul_nonneg (norm_nonneg _) (probeSize_nonneg _ _)) fun z => ?_
      rw [Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,abs_mul,Real.norm_eq_abs,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (probeSize_bound _ _ z) (abs_nonneg _))

theorem gauge_bound (z : Probe Y) : z.weight^p * |z.read f.val| ≤ gauge p f :=
  probeSize_bound p f z

theorem gauge_point (x : Site → Y) : |f.val x| ≤ gauge p f := by
  simpa only [Probe.weight,one_pow,one_mul,Probe.point_apply] using gauge_bound p f (.point x)

theorem gauge_gap {m : ℕ} {x y : Site → Y} (h : ∀ i ∈ box m, x i = y i) :
    (1+(m:ℝ))^p * |f.val x-f.val y| ≤ gauge p f := gauge_bound p f (.variation m x y h)

theorem gauge_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ z : Probe Y, z.weight^p * |z.read f.val| ≤ C) :
    gauge p f ≤ C := probeSize_le _ _ hC h

theorem gauge_mono {p q : ℕ} (hp : p ≤ q) : gauge p f ≤ gauge q f := by
  refine gauge_le _ _ (apply_nonneg _ _) fun z => ?_
  have hu : 1 ≤ z.weight := by cases z <;> simp [Probe.weight]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hu hp) (abs_nonneg _)).trans
    (gauge_bound _ _ _)

@[instance_reducible] def localTopology (Y : Type) : TopologicalSpace ↥(localized Y) :=
  (show SeminormFamily ℝ ↥(localized Y) ℕ from gauge).moduleFilterBasis.topology

theorem local_withSeminorms (Y : Type) :
    let _ := localTopology Y
    WithSeminorms (gauge (Y := Y)) := by
  intro
  exact ⟨rfl⟩

theorem local_polynormable (Y : Type) :
    let _ := localTopology Y
    PolynormableSpace ℝ ↥(localized Y) := by
  intro
  exact (local_withSeminorms Y).toPolynormableSpace

end UniqueCFT.Report.Null
end
