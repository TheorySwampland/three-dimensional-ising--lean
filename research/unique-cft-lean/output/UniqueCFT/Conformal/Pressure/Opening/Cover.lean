module

public import UniqueCFT.Geometry.Pulse.Short.Reach
public import UniqueCFT.Entropy.Pulse.NotchMotion
public import UniqueCFT.Entropy.Pulse.SeamSplit
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
import Mathlib.Tactic.FunProp

/-!
# Covering the enlarged region by one tilted opening

Causal propagation is on the graph with a flat upper half. This keeps
every prescribed planar exclusion in its original coordinates. The
edge itself is filled locally in the tilted frame.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Opening

open Geometry.Wedge Geometry.Pulse Pulse PulseWord.Algebra Set
open UniqueCFT.Modular.Inclusion

def sheet (I : Set ℝ) (e : ℝ) : Set ℂ :=
  {z | z.re ∈ I ∧ -e < z.im ∧ z.im < 0}

theorem sheet_open {I : Set ℝ} (hi : IsOpen I) (e : ℝ) :
    IsOpen (sheet I e) :=
  (hi.preimage Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {g : Profile} {I : Set ℝ} {U : Set ℂ} {r D : ℝ}

def motion (K : Kinematics G) (hr : 0 < r) :
    Capped.TiltMotion G.net G.vacuum hr 0 where
  u := boostAt G.vacuum (G.net.cut 0) r⁻¹
  fixed := by
    rw [boostAt_eq G.base]
    exact UniqueCFT.Modular.unitary_vacuum G.base.1 G.base.2 _
  image A ho := by
    have he : boost r⁻¹ = tilt hr 0 := by
      funext p
      simp [boost,tilt_apply,div_eq_mul_inv,mul_comm]
    rw [K.boost_image _ (inv_pos.mpr hr) _ ho,he]

def cell (N : Net H) (hr : 0 < r) (I : Set ℝ) (D : ℝ) :=
  chartNet N (tilt hr 0) (sheet I (r*D))

theorem seam (K : Kinematics G) (hh : HorizontalRemoval G.net) (hr : 0 < r)
    (hi : IsOpen I) (hu : IsOpen U) {z : ℂ} (hz : z.re ∈ I) (hb : -(r*D) < z.im)
    (hw : tilt hr 0 (plane z) ∈ develop U) :
    tilt hr 0 (plane z) ∈ G.net.localRegion (G.net.alg
      ((region 0 ∩ develop U) ∪ (tilt hr 0 '' develop (sheet I (r*D))))) := by
  let A := {y : ℂ | y.re ∈ I ∧ -(r*D) < y.im ∧ tilt hr 0 (plane y) ∈ develop U}
  have ha : IsOpen A :=
    (hi.preimage Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_develop hu).preimage (by fun_prop)))
  have hv := ((isOpen_region 0).inter (isOpen_develop hu)).union
    ((tilt hr 0).isOpenMap _ (isOpen_develop (sheet_open hi (r*D))))
  refine (motion K hr).remove hh ha hv ?_ (show z ∈ A from ⟨hz,hb,hw⟩)
  intro y hy he
  rcases lt_or_gt_of_ne he with hn | hn
  · right
    apply mem_image_of_mem
    change y ∈ plane ⁻¹' develop _
    rw [plane_develop]
    exact ⟨hy.1,hy.2.1,hn⟩
  · refine Or.inl ⟨?_,hy.2.2⟩
    rw [show (0 : Profile) = const 0 from rfl, region_const]
    exact ⟨mul_pos hr hn,by simpa [tilt_apply,plane] using div_pos hn hr⟩

theorem cover (K : Kinematics G) (hh : HorizontalRemoval G.net) (hp : Propagates G.net)
    (hr : 0 < r) (hr' : r ≤ 1) (hi : IsOpen I) (hu : IsOpen U)
    (hd : 0 < D) (hb : ∀ x, -D < g x)
    (ht : ∀ x, g x < 0 → ∀ y, |x-y| < r*D → y ∈ I) :
    G.net.alg (region g ∩ develop U) ≤
      join (G.net.alg (region 0 ∩ develop U)) (cell G.net hr I D) := by
  let S := region (0 : Profile) ∩ develop U
  let T := tilt hr 0 '' develop (sheet I (r*D))
  have hs : IsOpen S := (isOpen_region _).inter (isOpen_develop hu)
  have ht' : IsOpen T := (tilt hr 0).isOpenMap _ (isOpen_develop (sheet_open hi _))
  have ho := hs.union ht'
  rw [cell,chartNet,← alg_union _ hs ht']
  let M := G.net.alg (S ∪ T)
  refine (hp (Geometry.Pulse.Short.hinge hr hr') _ _
    ((isOpen_region g).inter (isOpen_develop hu))
    (G.net.isOpen_localRegion M) ?_).trans (G.net.localRegion_le M)
  intro p h q hq hn
  rcases Geometry.Pulse.Short.hinge_cases hq with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
  · refine ⟨S,hs,⟨?_,?_⟩,G.net.mono subset_union_left⟩
    · rw [show (0 : Profile) = const 0 from rfl,region_const]
      exact ⟨hz,hz⟩
    · change z ∈ plane ⁻¹' develop U
      rw [plane_develop]
      exact h.2 (mem_shadow.mpr hn)
  · obtain ⟨hz',hs'⟩ := Geometry.Pulse.Short.reach hd hb ht h.1 hz hn
    rcases hz.eq_or_lt with he | he
    · have he' : tilt hr 0 (plane z) = plane z := by simp [tilt_apply,plane,he]
      refine seam K hh hr hi hu hz' hs' ?_
      rw [he'] at hn ⊢
      change z ∈ plane ⁻¹' develop U
      rw [plane_develop]
      exact h.2 (mem_shadow.mpr hn)
    · refine ⟨T,ht',mem_image_of_mem _ ?_,G.net.mono subset_union_right⟩
      change z ∈ plane ⁻¹' develop _
      rw [plane_develop]
      exact ⟨hz',hs',he⟩

end UniqueCFT.Entropy.Pressure.Opening
end
