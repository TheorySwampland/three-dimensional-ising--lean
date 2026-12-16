module

public import UniqueCFT.Conformal.Modular.Inclusion.Path
public import UniqueCFT.Geometry.Wedge.Offset

/-!
# The kinematic input before constructing any profile path

The ordinary wedge and physical Poincaré transformations are the only
motions in these data. Nonempty open sets have cyclic vacuum.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

structure Ground (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] where
  net : Net E
  vacuum : E
  cyclic : ∀ R, IsOpen R → R.Nonempty → Cyclic (net.alg R) vacuum
  locality : Local net.alg

variable (G : Ground E) {f : Profile}

theorem Ground.standardCut (hf : Allowed f) : StandardAt (G.net.cut f) G.vacuum := by
  refine ⟨G.cyclic _ (isOpen_region f) hf.nonempty, ?_⟩
  obtain ⟨c,hc⟩ := hf.lower
  obtain ⟨p,hp⟩ := (Allowed.const (-c)).nonempty
  have hn : (opposite f).Nonempty := by
    refine ⟨reflect p, ?_⟩
    change reflect (reflect p) ∈ region (-f)
    have he : reflect (reflect p) = p := by simp [reflect]
    rw [he]
    exact region_anti (f := -f) (g := const (-c)) (fun x => neg_le_neg (hc x)) hp
  intro x
  apply closure_mono _ (G.cyclic _ (isOpen_opposite f) hn x)
  rintro _ ⟨A,rfl⟩
  exact ⟨⟨A.val,G.locality.opposite_le f A.property⟩, rfl⟩

theorem Ground.base : StandardAt (G.net.cut 0) G.vacuum :=
  G.standardCut Allowed.zero

structure Kinematics (G : Ground E) where
  weyl : Weyl (Motion E)
  vacuum_weyl : ∀ a b, weyl.op a b G.vacuum = G.vacuum
  vacuum_vertical : ∀ c, weyl.vertical c G.vacuum = G.vacuum
  weyl_image : ∀ a b R, IsOpen R →
    conjugate (weyl.op a b) (G.net.alg R) = G.net.alg (weylMove a b '' R)
  vertical_image : ∀ c R, IsOpen R →
    conjugate (weyl.vertical c) (G.net.alg R) = G.net.alg (nullMove 0 0 c '' R)
  boost_image : ∀ r, 0 < r → ∀ R, IsOpen R →
    conjugate (boostAt G.vacuum (G.net.cut 0) r) (G.net.alg R) = G.net.alg (boost r '' R)
  boost_weyl : ∀ r, 0 < r → ∀ a b, boostAt G.vacuum (G.net.cut 0) r * weyl.op a b =
    weyl.op a (r*b) * boostAt G.vacuum (G.net.cut 0) r
  boost_vertical : ∀ r, 0 < r → ∀ c, boostAt G.vacuum (G.net.cut 0) r * weyl.vertical c =
    weyl.vertical (r*c) * boostAt G.vacuum (G.net.cut 0) r
  mirror_image : ∀ R, IsOpen R →
    (mirror G.base).image (G.net.alg R) = G.net.alg (reflect ⁻¹' R)

namespace Kinematics

variable {G} (K : Kinematics G)
include K

theorem vertical_cut (c : ℝ) (f : Profile) :
    conjugate (K.weyl.vertical c) (G.net.cut f) = G.net.cut (const c + f) := by
  rw [Net.cut, K.vertical_image _ _ (isOpen_region _), Geometry.Wedge.vertical_image]
  rfl

theorem positive_half (hf : 0 ≤ f) (t : ℝ) (ht : 0 ≤ t) :
    conjugate (boostAt G.vacuum (G.net.cut 0) (Real.exp t)) (G.net.cut f) ≤ G.net.cut f := by
  change conjugate (boostAt G.vacuum (G.net.cut 0) (Real.exp t)) (G.net.alg (region f)) ≤ _
  rw [K.boost_image _ (Real.exp_pos _) _ (isOpen_region _),
    boost_region (Real.exp_pos t)]
  apply G.net.cut_anti
  intro x
  exact le_mul_of_one_le_left (hf x) (Real.one_le_exp_iff.mpr ht)

theorem positive_path (ha : Allowed f) (hf : 0 ≤ f) :
    ∃ U, ReflectedPath G.base (G.net.cut f) U :=
  of_halfSided G.base (G.standardCut ha) (G.net.cut_anti hf) (K.positive_half hf)

theorem vertical_path (c : ℝ) :
    Geometry.Wedge.Path (canonical G.vacuum) (G.net.cut 0)
      (G.net.cut (const c)) (K.weyl.vertical.scale c) where
  fix _ := K.vacuum_vertical _
  move := by
    change conjugate (K.weyl.vertical (c*1)) _ = _
    rw [mul_one, K.vertical_cut, add_zero]
  scale r hr t := by
    change boostAt _ _ _ * K.weyl.vertical (c*t) = K.weyl.vertical (c*(r*t)) * _
    rw [K.boost_vertical _ hr, mul_left_comm r c]
    rfl

end Kinematics
end UniqueCFT.Modular.Inclusion
end
