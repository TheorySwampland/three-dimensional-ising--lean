module

public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics

/-!
# Signed profiles without signed half-sided inclusions

Two positive profiles differing by one constant have canonical paths.
The action of the ordinary translation on their algebras forces the
commutation needed for every signed constant offset.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion.Kinematics

open Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} (K : Kinematics G) {f : Profile} {U : Flow (Motion E)}

theorem vertical_reflect (t : ℝ) (x : E) :
    (mirror G.base).act (K.weyl.vertical t x) =
      K.weyl.vertical (-t) ((mirror G.base).act x) := by
  obtain ⟨V,hV⟩ := K.positive_path (Allowed.const 1) (fun _ => zero_le_one)
  have he := hV.reflect t x
  rw [hV.path.unique (K.vertical_path 1)] at he
  simpa only [Flow.scale, one_mul] using he

theorem vertical_route (c : ℝ) :
    ReflectedPath G.base (G.net.cut (const c)) (K.weyl.vertical.scale c) where
  path := K.vertical_path c
  reflect t x := by
    simpa only [Flow.scale, mul_neg] using K.vertical_reflect (c*t) x

theorem vertical_commute (hu : ReflectedPath G.base (G.net.cut f) U)
    (ha : Allowed f) (hf : 0 ≤ f) (s t : ℝ) :
    Commute (K.weyl.vertical s) (U t) := by
  have hp : 0 ≤ const 1 + f := add_nonneg (fun _ => zero_le_one) hf
  obtain ⟨V,hV⟩ := K.positive_path ((Allowed.const 1).add ha) hp
  have hm : conjugate (K.weyl.vertical.scale 1 1) (G.net.cut f) = G.net.cut (const 1+f) := by
    simpa only [Flow.scale, one_mul] using K.vertical_cut 1 f
  have he := (K.vertical_path 1).commute hu.path hV.path hm s t
  simpa only [Flow.scale, one_mul] using he

include K in
theorem path_exists (hf : Allowed f) : ∃ U, ReflectedPath G.base (G.net.cut f) U := by
  obtain ⟨c,g,hg,hp,rfl⟩ := hf.offset
  obtain ⟨U,hU⟩ := K.positive_path hg hp
  have hm : conjugate (K.weyl.vertical.scale c 1) (G.net.cut g) = G.net.cut (const c+g) := by
    simpa only [Flow.scale, mul_one] using K.vertical_cut c g
  exact (K.vertical_route c).combine hU
    (fun s t => K.vertical_commute hU hg hp (c*s) t) hm

open Classical in
def profile (K : Kinematics G) (f : Profile) : Flow (Motion E) :=
  if hf : Allowed f then (K.path_exists hf).choose else Flow.trivial _

theorem route (hf : Allowed f) : ReflectedPath G.base (G.net.cut f) (K.profile f) := by
  rw [profile, dite_eq_left hf]
  exact (K.path_exists hf).choose_spec

def system (K : Kinematics G) : System E where
  net := G.net
  modular := canonical G.vacuum
  weyl := K.weyl
  flow := K.profile
  path hf := (K.route hf).path
  vacuum_weyl := K.vacuum_weyl
  vacuum_vertical := K.vacuum_vertical
  weyl_image := K.weyl_image
  vertical_image := K.vertical_image
  boost_image := K.boost_image
  boost_weyl := K.boost_weyl
  boost_vertical := K.boost_vertical

def reflection (K : Kinematics G) : Reflection K.system where
  mirror := (mirror G.base).image
  base := conjugation_image G.base.1 G.base.2
  geometric := K.mirror_image
  reverse hf t := (K.route hf).reverse t

end UniqueCFT.Modular.Inclusion.Kinematics
end
