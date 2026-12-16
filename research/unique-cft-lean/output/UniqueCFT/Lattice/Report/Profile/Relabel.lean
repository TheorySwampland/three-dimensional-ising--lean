module

public import UniqueCFT.Lattice.Report.Profile.Mark
public import UniqueCFT.Lattice.Report.Null.Resampling.RelabelProjection
public import UniqueCFT.Lattice.Report.Spatial.LayerBracket
public import UniqueCFT.Analysis.Rigidity.Profile.CovariantPair

/-! A relabeling of the marked finite reports acts on the output
of the limiting bilinear coefficient. The input insertions are fixed
and the change of coordinates is contravariant on the lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open scoped TensorProduct

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H]

theorem relabel_pair (r : Relabel Y) (J U : Local B Y) (z : Site) :
    r.reading.baseChange B (prod B Y J (shiftA B Y z U)) =
      prod B Y (r.reading.baseChange B J)
        (shiftA B Y (r.site.symm z) (r.reading.baseChange B U)) := by
  refine eval_ext fun x => ?_
  rw [r.reading_eval,eval_prod,eval_prod,shiftA_eval,shiftA_eval,r.reading_eval,r.reading_eval,
    r.table_shift,Equiv.apply_symm_apply]

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] Z}
    {J : V →ₗ[ℝ] Local B Y} {U : W →ₗ[ℝ] Local B Y}
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z} {b : ℕ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

theorem relabel_table (r : Relabel Y) (T : Z →L[ℝ] Z)
    (hL : ∀ f, D (L (r.reading.baseChange B f)) = T (D (L f)))
    (hJ : ∀ v, r.reading.baseChange B (J v) = J v)
    (hU : ∀ w, r.reading.baseChange B (U w) = U w)
    (z : Site) (v : V) (w : W) :
    table L D J U (r.site.symm z) v w = T (table L D J U z v w) := by
  rw [table_apply,table_apply,← hL,relabel_pair,hJ,hU]

theorem relabel_kernel [CompleteSpace Z]
    (h : Scheme b (Rigidity.Profile.radial (Fin 3)) (coupling A E F) (table L D J U))
    (r : Relabel Y) (R : Vector → Vector) (T : Z →L[ℝ] Z)
    (hs : ∀ n z, R (site b n z) = site b n (r.site.symm z))
    (hR : Continuous R) (h₀ : ∀ x, x ≠ 0 → R x ≠ 0)
    (hF : ∀ z, T (F z) = F (T z))
    (hL : ∀ f, D (L (r.reading.baseChange B f)) = T (D (L f)))
    (hJ : ∀ v, r.reading.baseChange B (J v) = J v)
    (hU : ∀ w, r.reading.baseChange B (U w) = U w)
    {x : Vector} (hx : x ≠ 0) (v : V) (w : W) :
    Rigidity.Profile.kernel b (coupling A E F) (table L D J U) (R x) v w =
      T (Rigidity.Profile.kernel b (coupling A E F) (table L D J U) x v w) := by
  have hρ (m : ℕ) (z : Site) : r.site.symm (m • z) = m • r.site.symm z := by
    apply r.site.injective
    rw [Equiv.apply_symm_apply,r.site_nsmul,Equiv.apply_symm_apply]
  exact h.covariant_pair r.site.symm R T hρ hs hR h₀ hF
    (relabel_table r T hL hJ hU) hx v w

end UniqueCFT.Report.Profile
end
