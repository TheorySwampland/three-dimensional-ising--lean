module

public import UniqueCFT.Conformal.Modular.Sector.Matrix
public import UniqueCFT.Conformal.Modular.Sector.Four
public import UniqueCFT.Conformal.Modular.Table.Jump
public import UniqueCFT.Conformal.Modular.Table.Translation
import Mathlib.Tactic.Positivity

/-! A single dimensionless profile determines a nested family of
sectors. Its right intersection recovers the sector algebra outside a
countable set of radii. An inward translation tending to zero is allowed
when bounding the moving algebras by larger members of this family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Sector

open Geometry.Wedge Geometry.Sector UniqueCFT.Modular.Inclusion Table Filter MeasureTheory Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {F : Profile} {R : ℝ} {T : Translation H}
    {M : ℕ → VonNeumannAlgebra H} {d : ℕ → Point}

theorem ae_regular (G : Ground H) [TopologicalSpace.SeparableSpace H] (hf : Fits 1 1 0 F) :
    ∀ᵐ R : ℝ, RightRegular (fun t => G.net.alg (sector ((2*t)⁻¹ • F) (2*t))) R := by
  refine ae_iff.mpr ((countable_jump ?_).measure_zero _)
  intro s t hst
  apply G.net.mono
  intro p hp
  have hs : 0 < 2*s := (cone_height hp.1).trans hp.2
  exact scaled_mono (fun y => zero_le_one.trans (hf.lower y)) hs
    (mul_le_mul_of_nonneg_left hst two_pos.le) hp

theorem converges_of_outer (hR : 0 < R) (hf : Fits 1 1 0 F)
    (hreg : RightRegular (fun t => G.net.alg (sector ((2*t)⁻¹ • F) (2*t))) R)
    (hv : ∀ d, T.op d G.vacuum = G.vacuum)
    (hm : ∀ j, StandardAt (M j) G.vacuum)
    (hi : LocalLower G.net (sector ((2*R)⁻¹ • F) (2*R)) M atTop)
    (hd : Tendsto d atTop (𝓝 0))
    (ho : ∀ b : ℝ, R < b → ∀ᶠ j in atTop, conjugate (translation T (d j)) (M j) ≤
      G.net.alg (sector ((2*b)⁻¹ • F) (2*b))) :
    Converges G.vacuum M (G.net.alg (sector ((2*R)⁻¹ • F) (2*R))) := by
  have hu : ToIdentity (fun j => translation T (d j)) atTop := fun x => T.tendsto_op hd x
  let B (b : ℝ) := G.net.alg (sector ((2*b)⁻¹ • F) (2*b))
  have hb : IsGLB (Set.range (fun b : Ioi R => B b)) (B R) := by
    rw [show Set.range (fun b : Ioi R => B b) = B '' Ioi R by
      ext Y
      simp only [Set.mem_range, Subtype.exists, Set.mem_Ioi, Set.mem_image, exists_prop]]
    exact hreg
  intro r hr
  exact local_sandwich (scaled_standard G (by positivity : 0 < 2*R) hf).realized
    (fun j => (hm j).realized) (isOpen_sector _ _) hi hu (fun j => hv (d j))
    hb (fun b => ho b b.property) hr

end UniqueCFT.Modular.Sector
end
