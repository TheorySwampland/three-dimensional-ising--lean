module

public import UniqueCFT.Geometry.Sector.Region
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Entropy.Pulse.FrameMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Null rotations translate the angular coordinate of a cone cut -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector Geometry.RayCut UniqueCFT.Modular.Inclusion Entropy.Pulse Set

theorem cone_shift_subset (t : ℝ) (F : Profile) :
    weylMove 0 t '' cone F ⊆ cone (fun y => F (y-t)) := by
  apply interior_maximal _ (open_weylMove _ _ (isOpen_cone _))
  rintro _ ⟨p,hp,rfl⟩
  have h := cone_depth hp
  have hn : 0 < -p.1 := by simpa [depth] using h
  have hn₁ : p.1 ≠ 0 := (neg_pos.mp hn).ne
  have hd : depth 0 (weylMove 0 t p) = depth 0 p := rfl
  have hh : height 0 (weylMove 0 t p) = height 0 p := by
    simp only [height, weylMove, nullMove, depth, zero_sub]
    field_simp
    ring
  refine ⟨h, hh.symm ▸ cone_height hp, fun y => ?_⟩
  have he : y - (weylMove 0 t p).2.1 / depth 0 p = y - t - p.2.1 / depth 0 p := by
    simp only [weylMove, nullMove, depth, zero_sub]
    field_simp
    ring
  rw [price, hd, hh, he]
  exact cone_le hp _

theorem cone_shift_image (t : ℝ) (F : Profile) :
    weylMove 0 t '' cone F = cone (fun y => F (y-t)) := by
  refine Subset.antisymm (cone_shift_subset t F) ?_
  intro p hp
  refine ⟨weylMove (-0) (-t) p,?_,weylMove_inv _ _ _⟩
  have h := cone_shift_subset (-t) (fun y => F (y-t)) ⟨p,hp,rfl⟩
  simpa using h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

theorem cone_shift (K : Kinematics G) (t : ℝ) (F : Profile) :
    conjugate (K.weyl.op 0 t) (G.net.alg (cone F)) = G.net.alg (cone (fun y => F (y-t))) := by
  rw [K.weyl_image _ _ _ (isOpen_cone _),cone_shift_image]

end UniqueCFT.Modular.Sector
end
