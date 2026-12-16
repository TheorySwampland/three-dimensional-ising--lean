module

public import UniqueCFT.Geometry.Pulse.RailCover
public import UniqueCFT.Geometry.Wedge.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A tilted plane inside a null wedge

For any compact set in the wedge, a sufficiently shallow plane sees
the entire causal shadow of the compact set strictly inside the wedge.
The plane is chosen below the profile in the second null coordinate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set Filter
open scoped Topology

variable {r c M L d : ℝ} {g : ℝ → ℝ} {K : Set Point}

def tilt (hr : 0 < r) (c : ℝ) : Point ≃ₜ Point where
  toFun p := (r*p.1,p.2.1,p.2.2/r+c)
  invFun p := (p.1/r,p.2.1,r*(p.2.2-c))
  left_inv := by intro p; simp [hr.ne', mul_div_cancel₀ _ hr.ne']
  right_inv := by intro p; simp [hr.ne', mul_div_cancel₀ _ hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem tilt_apply (hr : 0 < r) (c : ℝ) (p : Point) :
    tilt hr c p = (r*p.1,p.2.1,p.2.2/r+c) := rfl

theorem tilt_plane (hr : 0 < r) (c : ℝ) (z : ℂ) :
    (tilt hr c (plane z)).1 = r^2 * ((tilt hr c (plane z)).2.2 - c) := by
  simp only [tilt_apply, plane, add_sub_cancel_right]
  field_simp

theorem tilt_spacelike (hr : 0 < r) (c : ℝ) (p q : Point) :
    spacelike (tilt hr c p) (tilt hr c q) ↔ spacelike p q := by
  simp only [spacelike, tilt_apply, add_sub_add_right_eq_sub]
  rw [← mul_sub, ← sub_div, mul_comm r, mul_assoc, mul_div_cancel₀ _ hr.ne']

private theorem margin (hk : IsCompact K) (hs : K ⊆ region g) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ K, d < p.1 ∧ (p.1,p.2.1,p.2.2-d) ∈ region g := by
  have he : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ p ∈ K, u < p.1 ∧ (p.1,p.2.1,p.2.2-u) ∈ region g := by
    apply hk.eventually_forall_of_forall_eventually
    intro p hp
    have ho : IsOpen {v : ℝ × Point | v.1 < v.2.1 ∧
        (v.2.1,v.2.2.1,v.2.2.2-v.1) ∈ region g} :=
      (isOpen_lt continuous_fst (continuous_fst.comp continuous_snd)).inter
        ((isOpen_region g).preimage (f := fun v : ℝ × Point =>
          (v.2.1,v.2.2.1,v.2.2.2-v.1)) (by fun_prop))
    exact ho.eventually_mem (show ((0 : ℝ),p) ∈ _ from
      ⟨pos_of_mem (hs hp), by simpa using hs hp⟩)
  exact (eventually_mem_nhdsWithin.and (he.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ ∀ p ∈ K, d < p.1 ∧ (p.1,p.2.1,p.2.2-d) ∈ region g).exists

private theorem height {p q : Point} (hd : 0 < d) (hq : q.1 < p.1)
    (hp : (p.1,p.2.1,p.2.2-d) ∈ region g)
    (he : ¬spacelike p q) (hc : ∀ x, c ≤ g x) :
    c < q.2.2 ∧ (0 < q.1 → g q.2.1 + d ≤ q.2.2) := by
  have hpos : 0 < p.1 := pos_of_mem (p := (p.1,p.2.1,p.2.2-d)) hp
  have ht : g p.2.1 < p.2.2 - d := by
    simpa [cover] using lt_cover hp p.2.1
  have hy : p.2.2 ≤ q.2.2 := by
    by_contra! hh
    exact he (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hq) (sub_pos.mpr hh)) (sq_nonneg _))
  refine ⟨by linarith only [hy, ht, hc p.2.1, hd], fun h₁ => ?_⟩
  have hv : g q.2.1 ≤ p.2.2 - d + (p.2.1-q.2.1)^2 / p.1 := le_cover hp _
  rw [← sub_le_iff_le_add', le_div_iff₀ hpos] at hv
  simp only [spacelike, not_lt] at he
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hv, he, mul_nonneg h₁.le (sub_nonneg.mpr hy)]

/-- The shadow estimate also applies to unbounded sets with a uniform
margin in both null coordinates. -/
theorem exists_tilt_of_margin (hg : Continuous g) (hl : Slope g L)
    (hc : ∀ x, c ≤ g x) (hM : ∀ x, g x ≤ M) (hd : 0 < d)
    (hh : ∀ p ∈ K, d < p.1 ∧ (p.1,p.2.1,p.2.2-d) ∈ region g) :
    ∃ (r : ℝ) (hr : 0 < r), ∀ p ∈ K, ∀ z : ℂ,
      ¬spacelike p (tilt hr c (plane z)) → tilt hr c (plane z) ∈ region g := by
  have ho : IsOpen {r : ℝ | r^2*(M-c) < d ∧ L^2*(r^2*(M-c))/4 < d} :=
    (isOpen_lt (show Continuous fun r : ℝ => r^2*(M-c) by fun_prop) continuous_const).inter
      (isOpen_lt (show Continuous fun r : ℝ => L^2*(r^2*(M-c))/4 by fun_prop) continuous_const)
  obtain ⟨r,hr,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    ((ho.eventually_mem (by simp [hd] : (0 : ℝ) ∈ _)).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r^2*(M-c) < d ∧ L^2*(r^2*(M-c))/4 < d).exists
  refine ⟨r,hr,fun p hp z he => ?_⟩
  let q := tilt hr c (plane z)
  have hq : q.1 = r^2*(q.2.2-c) := tilt_plane hr c z
  rcases lt_or_ge M q.2.2 with ht | ht
  · have hl' := (hc 0).trans (hM 0)
    have he : 0 < q.1 := hq.symm ▸ mul_pos (sq_pos_of_pos hr) (sub_pos.mpr (hl'.trans_lt ht))
    exact mem_region_of_bound (p := q) hM he ht
  have hu : q.1 ≤ r^2*(M-c) := hq.trans_le
    (mul_le_mul_of_nonneg_left (by linarith only [ht]) (sq_nonneg _))
  obtain ⟨hq',hv⟩ := height hd (hu.trans_lt (h₁.trans (hh p hp).1)) (hh p hp).2 he hc
  have hpos : 0 < q.1 := hq.symm ▸ mul_pos (sq_pos_of_pos hr) (sub_pos.mpr hq')
  exact mem_region_of_height (p := q) hg hl hpos
    (by linarith only [hv hpos, h₂, mul_le_mul_of_nonneg_left hu (sq_nonneg L)])

theorem exists_tilt (hg : Continuous g) (hl : Slope g L) (hc : ∀ x, c ≤ g x)
    (hM : ∀ x, g x ≤ M) (hk : IsCompact K) (hs : K ⊆ region g) :
    ∃ (r : ℝ) (hr : 0 < r), ∀ p ∈ K, ∀ z : ℂ,
      ¬spacelike p (tilt hr c (plane z)) → tilt hr c (plane z) ∈ region g := by
  obtain ⟨d,hd,hh⟩ := margin hk hs
  exact exists_tilt_of_margin hg hl hc hM hd hh

/-! ## Cofinal planar developments -/

def tiltWindow (hr : 0 < r) (c : ℝ) (g : ℝ → ℝ) : Set ℂ :=
  plane ⁻¹' (tilt hr c ⁻¹' region g)

theorem open_tiltWindow (hr : 0 < r) (c : ℝ) (g : ℝ → ℝ) :
    IsOpen (tiltWindow hr c g) :=
  ((isOpen_region _).preimage (tilt hr c).continuous).preimage continuous_plane

theorem tilt_inside (hr : 0 < r) (c : ℝ) (g : ℝ → ℝ) :
    tilt hr c '' develop (tiltWindow hr c g) ⊆ region g := by
  let F := tilt hr c
  refine interior_maximal ?_ (F.isOpenMap _ (isOpen_develop (open_tiltWindow hr c g)))
  rintro _ ⟨p,hp,rfl⟩
  have ht : F (plane (otherFoot p)) ∈ region g := hp (otherFoot_mem p)
  have hq : 0 < (F p).1 := pos_of_mem (p := F (plane (otherFoot p))) ht
  refine ⟨hq, fun x => ?_⟩
  have h : spacelike p (F.symm (0,x,g x)) := by
    refine spacelike_of_shadow hp fun z hz => ?_
    rw [← tilt_spacelike hr c]
    change spacelike (F (plane z)) (F (F.symm (0,x,g x)))
    rw [F.apply_symm_apply]
    have hv : F (plane z) ∈ region g := hz
    have he : g x < (F (plane z)).2.2 + ((F (plane z)).2.1 - x)^2 /
        (F (plane z)).1 := lt_cover hv _
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ (pos_of_mem hv)] at he
    simp only [spacelike]
    linarith only [he]
  rw [← tilt_spacelike hr c] at h
  change spacelike (F p) (F (F.symm (0,x,g x))) at h
  rw [F.apply_symm_apply] at h
  change g x ≤ (F p).2.2 + ((F p).2.1 - x)^2 / (F p).1
  rw [← sub_le_iff_le_add', le_div_iff₀ hq]
  simp only [spacelike] at h
  linarith only [h]

theorem tilt_cofinal (e : Point ≃ₜ Point) (hg : Continuous g) (hl : Slope g L)
    (hc : ∀ x, c ≤ g x) (hM : ∀ x, g x ≤ M)
    (hk : IsCompact K) (hs : K ⊆ e ⁻¹' region g) :
    ∃ (r : ℝ) (hr : 0 < r) (A : Set ℂ), IsOpen A ∧
      K ⊆ (tilt hr c).trans e.symm '' develop A ∧
      (tilt hr c).trans e.symm '' develop A ⊆ e ⁻¹' region g := by
  have hi : e '' K ⊆ region g := image_subset_iff.mpr hs
  obtain ⟨r,hr,h⟩ := exists_tilt hg hl hc hM (hk.image e.continuous) hi
  refine ⟨r,hr,_,open_tiltWindow hr c g, ?_, ?_⟩
  · intro p hp
    refine ⟨(tilt hr c).symm (e p), ?_, by simp⟩
    intro z hz
    apply h (e p) (mem_image_of_mem e hp) z
    intro hq
    apply mem_shadow.mp hz
    rw [← tilt_spacelike hr c, Homeomorph.apply_symm_apply]
    exact hq
  · rintro _ ⟨p,hp,rfl⟩
    change e (e.symm (tilt hr c p)) ∈ region g
    rw [Homeomorph.apply_symm_apply]
    exact tilt_inside hr c g (mem_image_of_mem _ hp)

/-- Reflection heading outward at the first rail. -/
def firstRail : Point ≃ₜ Point where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_twice
  right_inv := reflect_twice
  continuous_toFun := continuous_reflect
  continuous_invFun := continuous_reflect

/-- Move the second rail to the first null plane. -/
def secondRail (a : ℝ) : Point ≃ₜ Point where
  toFun := shiftRail a
  invFun := shiftRail (-a)
  left_inv := by intro p; simp [shiftRail]
  right_inv := by intro p; simp [shiftRail]
  continuous_toFun := continuous_shiftRail _
  continuous_invFun := continuous_shiftRail _

end UniqueCFT.Geometry.Pulse
end
