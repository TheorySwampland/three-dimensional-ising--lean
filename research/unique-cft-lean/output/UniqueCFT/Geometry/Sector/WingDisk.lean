module

public import UniqueCFT.Geometry.Sector.WingDevelop
public import UniqueCFT.Geometry.Pulse.DevelopPlane

/-! A finite-speed sheet splits into its two swept parts and the planar
disk, leaving only the original boundary circle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse Set Metric

variable {R k : ℝ} {F : Profile} {p : Point}

theorem dev_empty (f : Slice) : dev f ∅ = ∅ := by
  apply eq_empty_of_forall_notMem
  intro p hp
  let q := atTime (f.height (position p)) (position p)
  have hq : q ∈ f.graph := by simp [Slice.graph, q]
  have hc : ¬spacelike p q := by
    rw [spacelike_dist,not_lt]
    simp [q]
  exact hp q hq hc

theorem disk_plane (hf : Fits 1 1 0 F) (k : ℝ) {z : ℂ} (hz : plane z ∈ disk R) :
    plane z ∈ patch R k F := by
  obtain ⟨hu,hx⟩ := plane_mem_disk.mp hz
  exact ⟨Or.inl ⟨rfl,hx.le⟩,domain_anti R hf.upper ((domain_roof (p := plane z) hu).mpr hx)⟩

theorem patch_split (hp : p ∈ patch R k F) (hne : p ∉ plane '' sphere 0 R) :
    p ∈ disk R ∨ ∃ i : Bool, p ∈ side R F i := by
  rcases hp.1 with ⟨he,hx⟩ | ⟨hx,_⟩
  · left
    have hq : plane (foot p) = p := Prod.ext he.symm rfl
    have hu := hp.2.1
    rcases hx.eq_or_lt with hx | hx
    · exfalso
      refine hne ⟨foot p, ?_, hq⟩
      have hr := (abs_nonneg _).trans hu.le
      have hs := pow_le_pow_left₀ (abs_nonneg _) hu.le 2
      rw [sq_abs] at hs
      rw [mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) hr,
        Complex.sq_norm, Complex.normSq_apply]
      rw [← sq, ← sq]
      change p.2.1^2 + p.2.2^2 = R^2
      rw [← sq_abs p.2.1, hx, width, Real.sq_sqrt (sub_nonneg.mpr hs), sub_add_cancel]
    rw [← hq]
    exact plane_mem_disk.mpr ⟨hu,hx⟩
  right
  rcases le_total 0 p.2.1 with h | h
  · exact ⟨true,hp.2,by rwa [abs_of_nonneg h] at hx⟩
  exact ⟨false,hp.2,by rwa [abs_of_nonpos h] at hx⟩

theorem disk_shadow (hf : Fits 1 1 0 F) (k : ℝ) (hp : p ∈ disk R) {q : Point}
    (hq : time q = 0) (hn : ¬spacelike p q) : q ∈ patch R k F := by
  have he : plane (position q) = q := by
    simpa only [hq,atTime,timeVector,show ((-0,0,0) : Point) = 0 by simp,add_zero]
      using atTime_position q
  have hm : position q ∈ shadow p := mem_shadow.mpr (he.symm ▸ hn)
  rw [← develop_disk] at hp
  rw [← he]
  exact disk_plane hf k (hp hm)

end UniqueCFT.Geometry.Sector.Wing
end
